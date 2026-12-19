/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.InnerProductSpace.NormDet
import PoincareCore.Part123
import PoincareCore.Part124
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => ContMDiff
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => DifferentiableAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContDiff
local notation:max "Qo" => ContMDiffAt
local notation:max "Qp" => LocallyCompactSpace
local notation:max "Qq" => ContMDiffOn
local notation:max "Qr" => MeasurableSpace
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => BorelSpace
local notation:max "Qu" => HasDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qc Y] [T2Space Y] [RegularSpace Y]
  [Qp Y]
theorem aeS5
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qp U] [Qp V]
    [Qp ↥(U ∩ V)] [Qp ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (nKb : Epi (bJW
      (an8 U hDY hU)
      (akm hU ade)
      (an9 hU ade alY)))
    (nKc : Epi (bJW
      (an8 V hDY hV)
      (akm hV ade)
      (an9 hV ade alY)))
    (jda : IsIso (a7q
      (an8 U hDY hU)
      (akm hU ade)
      (an9 hU ade alY)))
    (eJI : IsIso (a7q
      (an8 V hDY hV)
      (akm hV ade)
      (an9 hV ade alY)))
    (e8d : IsIso (a7q
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY))) :
    Epi (bJW
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (an9 (hU.union hV) ade alY)) := by
  apply aeS6 U V hU hV
    (an8 U hDY hU)
    (an8 V hDY hV)
    (an8 (U ∩ V) hDY (hU.inter hV))
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm hU ade)
    (akm hV ade)
    (akm (hU.inter hV) ade)
    (akm (hU.union hV) ade)
    (an9 hU ade alY)
    (an9 hV ade alY)
    (an9 (hU.inter hV) ade alY)
    (an9 (hU.union hV) ade alY)
    nKb nKc jda eJI e8d
    (aeS7 U V hU hV hDY ade alY)
    (slV U V hU hV hDY ade alY)
    (aeS4 U V hU hV hDY ade alY)
    ?_
  intro y hy
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (gjK U V hU hV 1) y hy
  exact ⟨w, hw⟩
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qc Y] [T2Space Y] [RegularSpace Y]
  [Qp Y]
theorem aeS8
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qp U] [Qp V]
    [Qp ↥(U ∩ V)] [Qp ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qm L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (jda : IsIso (a7q
      (an8 U hDY hU)
      (akm hU ade)
      (an9 hU ade alY)))
    (eJI : IsIso (a7q
      (an8 V hDY hV)
      (akm hV ade)
      (an9 hV ade alY)))
    (e8d : IsIso (a7q
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY)))
    (nKd : IsIso (beP
      (an8 U hDY hU)
      (akm hU ade)
      (an9 hU ade alY)))
    (nKe : IsIso (beP
      (an8 V hDY hV)
      (akm hV ade)
      (an9 hV ade alY)))
    (jdb : IsIso (beP
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY))) :
    IsIso (a7q
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (an9 (hU.union hV) ade alY)) := by
  let d2U := a7q
    (an8 U hDY hU)
    (akm hU ade)
    (an9 hU ade alY)
  let d2V := a7q
    (an8 V hDY hV)
    (akm hV ade)
    (an9 hV ade alY)
  let d2I := a7q
    (an8 (U ∩ V) hDY (hU.inter hV))
    (akm (hU.inter hV) ade)
    (an9 (hU.inter hV) ade alY)
  let d3U := beP
    (an8 U hDY hU)
    (akm hU ade)
    (an9 hU ade alY)
  let d3V := beP
    (an8 V hDY hV)
    (akm hV ade)
    (an9 hV ade alY)
  let d3I := beP
    (an8 (U ∩ V) hDY (hU.inter hV))
    (akm (hU.inter hV) ade)
    (an9 (hU.inter hV) ade alY)
  let d2h := cjW U V hU hV 2
  let dwN := b4c U V hU hV 2
  let dwO := cFQ U V hU hV 2
  let cFS := cjW U V hU hV 3
  let e8e := cdV U V 1
  let d2k := b39 U V 1
  let dLQ := cNL U V hU hV 0
  let djm := cdV U V 0
  let cXR := biprod.map d2U d2V
  let b8I := biprod.map d3U d3V
  let cNR := a7q
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm (hU.union hV) ade)
    (an9 (hU.union hV) ade alY)
  let : IsIso d2U := jda
  let : IsIso d2V := eJI
  let : IsIso d2I := e8d
  let : IsIso d3U := nKd
  let : IsIso d3V := nKe
  let : IsIso d3I := jdb
  let : IsIso cXR := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · apply (ModuleCat.mono_iff_injective _).mp
      infer_instance
    · apply (ModuleCat.epi_iff_surjective _).mp
      infer_instance
  let : IsIso b8I := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · apply (ModuleCat.mono_iff_injective _).mp
      infer_instance
    · apply (ModuleCat.epi_iff_surjective _).mp
      infer_instance
  apply aeS9 U V hU hV
    d2h dwN dwO cFS e8e d2k dLQ djm d2I cXR cNR
    (beP
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY)) b8I
  · intro a
    exact congrArg (fun f => f.hom a)
      (sk4 U V hU hV 2)
  · intro y
    have h := congrArg (fun f => f.hom y)
      (gjH U V hU hV 0)
    change (cdV U V 0).hom
        ((cNL U V hU hV 0).hom y) = 0 at h
    exact h
  · intro a
    have h := congrArg (fun f => f.hom a)
      (slV U V hU hV hDY ade alY)
    simpa [cXR, d2I, d2h, e8e] using h.symm
  · intro v
    exact congrArg (fun f => f.hom v)
      (aeTa U V hU hV hDY ade alY)
  · intro x
    have h := congrArg (fun f => f.hom x)
      (aeS1 U V hU hV hDY ade alY)
    simpa [cNR, d3I, dwO, dLQ] using h
  · intro z
    have h := congrArg (fun f => f.hom z)
      (slS U V hU hV hDY ade alY)
    simpa [b8I, d3I, cFS, djm] using h.symm
  · intro x hx
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (nJH U V hU hV 2) x hx
    exact ⟨w, hw⟩
  · intro z hz
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (sk3 U V hU hV 2) z hz
    exact ⟨x, hx⟩
  · intro y hy
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (gjK U V hU hV 0) y hy
    exact ⟨w, hw⟩
  · intro w hw
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (gjJ U V hU hV 1) w hw
    exact ⟨z, hz⟩
end Poincare.Topology
end
end
section
set_option maxHeartbeats 2400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
noncomputable section
universe u v
namespace PoincareMT.fjv
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {iota : Type v} [Fintype iota]
def i9q (phi : iota → M → ℝ) (x : M) : ℝ := ∑ i, phi i x ^ 2
theorem nzl (phi : iota → M → ℝ)
    (hsum : ∀ x, ∑ i, phi i x = 1) (x : M) : 0 < i9q phi x := by
  classical
  have hex : ∃ i, phi i x ≠ 0 := by
    by_contra h
    push_neg at h
    have hs := hsum x
    simp only [h, Finset.sum_const_zero] at hs
    norm_num at hs
  obtain ⟨i, hi⟩ := hex
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (phi j x)) (Finset.mem_univ i))
private theorem adYs {aXm : Type*}
    (f : aXm → M → ℝ) (s : Finset aXm)
    (hf : ∀ j ∈ s, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contMDiff_const (c := (0 : ℝ))
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
theorem adYt (phi : iota → M → ℝ)
    (jw : ∀ i, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (phi i)) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (i9q phi) := by
  have hterm (i : iota) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => phi i x ^ 2) := by
    simpa only [pow_two, smul_eq_mul, Pi.mul_def] using (jw i).smul (jw i)
  exact adYs _ Finset.univ (fun i _ => hterm i)
def eFR (phi : iota → M → ℝ) (x : M) : ℝ :=
  (Real.sqrt (i9q phi x))⁻¹
theorem adYu (phi : iota → M → ℝ)
    (jw : ∀ i, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (phi i))
    (hsum : ∀ x, ∑ i, phi i x = 1) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (eFR phi) := by
  apply contMDiffOn_univ.mp
  exact nzn
    (r7M (adYt phi jw).contMDiffOn
      (fun x _ => ne_of_gt (nzl phi hsum x)))
    (fun x _ => ne_of_gt (Real.sqrt_pos.mpr (nzl phi hsum x)))
theorem adYv (phi : iota → M → ℝ)
    (hsum : ∀ x, ∑ i, phi i x = 1) (x : M) :
    (∑ i, (eFR phi x * phi i x) ^ 2) = 1 := by
  have hpos := nzl phi hsum x
  calc
    (∑ i, (eFR phi x * phi i x) ^ 2) =
        (eFR phi x) ^ 2 * i9q phi x := by
      simp only [mul_pow, Finset.mul_sum, i9q]
    _ = 1 := by
      rw [eFR, inv_pow, Real.sq_sqrt hpos.le]
      exact inv_mul_cancel₀ hpos.ne'
def dwf (g : RiemannianMetric n M) (p : iota → M)
    (phi : iota → M → ℝ) (ij : iota × Fin n) (x : M) : Qb (𝓡 n) x :=
  eFR phi x • (phi ij.1 x • g3g g (p ij.1) ij.2 x)
theorem adYw (g : RiemannianMetric n M) (p : iota → M)
    (phi : iota → M → ℝ) (jw : ∀ i, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (phi i))
    (hsum : ∀ x, ∑ i, phi i x = 1)
    (hsupport : ∀ i, tsupport (phi i) ⊆ (chartAt E (p i)).source) (ij : iota × Fin n) :
    Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (dwf g p phi ij)) := by
  have j8 := (jw ij.1).contMDiffOn.smul_section_of_tsupport
    (chartAt E (p ij.1)).open_source (hsupport ij.1)
    (adYx g (p ij.1) ij.2)
  exact (adYu phi jw hsum).smul_section j8
theorem adYy (g : RiemannianMetric n M) (p : iota → M)
    (phi : iota → M → ℝ) (hsum : ∀ x, ∑ i, phi i x = 1)
    (hsupport : ∀ i, tsupport (phi i) ⊆ (chartAt E (p i)).source)
    (x : M) (v : Qb (𝓡 n) x) :
    (∑ ij : iota × Fin n,
      g.inner x (dwf g p phi ij x) v • dwf g p phi ij x) = v := by
  classical
  have hlocal (i : iota) :
      (∑ j : Fin n, g.inner x (dwf g p phi (i, j) x) v •
        dwf g p phi (i, j) x) =
          (eFR phi x * phi i x) ^ 2 • v := by
    by_cases hzero : phi i x = 0
    · simp [dwf, hzero]
    have hx : x ∈ (chartAt E (p i)).source :=
      hsupport i (subset_tsupport (phi i) hzero)
    calc
      (∑ j : Fin n, g.inner x (dwf g p phi (i, j) x) v •
          dwf g p phi (i, j) x) =
          (eFR phi x * phi i x) ^ 2 •
            (∑ j : Fin n, g.inner x (g3g g (p i) j x) v •
              g3g g (p i) j x) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [dwf, map_smul, ContinuousLinearMap.smul_apply,
          smul_eq_mul, smul_smul]
        congr 1
        ring
      _ = _ := by rw [adYz g (p i) x hx v]
  calc
    (∑ ij : iota × Fin n,
        g.inner x (dwf g p phi ij x) v • dwf g p phi ij x) =
        ∑ i, ∑ j : Fin n, g.inner x (dwf g p phi (i, j) x) v •
          dwf g p phi (i, j) x := Fintype.sum_prod_type _
    _ = ∑ i, (eFR phi x * phi i x) ^ 2 • v :=
      Finset.sum_congr rfl (fun i _ => hlocal i)
    _ = (∑ i, (eFR phi x * phi i x) ^ 2) • v := (Finset.sum_smul).symm
    _ = v := by rw [adYv phi hsum x, one_smul]
theorem adYA [T2Space M] [CompactSpace M]
    (g : RiemannianMetric n M) :
    ∃ k : ℕ, ∃ F : Fin k → aw8.akQ (n := n) (M := M),
      ∀ (x : M) (v : Qb (𝓡 n) x),
        (∑ i, g.inner x (F i x) v • F i x) = v := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (chartAt E p).source) (fun p => (chartAt E p).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  let p : s → M := Subtype.val
  have hcover : (univ : Set M) ⊆ ⋃ i : s, (chartAt E (p i)).source := by
    intro x hx
    have h := hs hx
    simp only [mem_iUnion] at h
    obtain ⟨y, hys, hxy⟩ := h
    exact mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩
  obtain ⟨phi, jw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 n)
    isClosed_univ (fun i : s => (chartAt E (p i)).source)
    (fun i => (chartAt E (p i)).open_source) hcover
  have hsmooth (i : s) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (phi i) := (phi i).contMDiff
  have hsum (x : M) : ∑ i : s, phi i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using phi.sum_eq_one (mem_univ x)
  let F : s × Fin n → aw8.akQ (n := n) (M := M) := fun ij =>
    ⟨dwf g p (fun i x => phi i x) ij,
      adYw g p (fun i x => phi i x) hsmooth hsum jw ij⟩
  let e := Fintype.equivFin (s × Fin n)
  refine ⟨Fintype.card (s × Fin n), fun j => F (e.symm j), ?_⟩
  intro x v
  calc
    (∑ j, g.inner x (F (e.symm j) x) v • F (e.symm j) x) =
        ∑ ij : s × Fin n, g.inner x (F ij x) v • F ij x :=
      e.symm.sum_comp (fun ij : s × Fin n => g.inner x (F ij x) v • F ij x)
    _ = v := adYy g p (fun i x => phi i x) hsum jw x v
end PoincareMT.fjv
end
end
section
set_option maxHeartbeats 1600000
open Set
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u v
namespace PoincareMT.aw8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def c6x (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (p : M) (a : Fin n) (i : iota)
    (z : ModelE) : ℝ :=
  g.inner ((chartAt ModelE p).symm z) (F i ((chartAt ModelE p).symm z))
    (anS.oX p a ((chartAt ModelE p).symm z))
theorem kAW (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (p : M) (a : Fin n) (i : iota) :
    Qj ℝ ∞ (c6x g F p a i) (chartAt ModelE p).target := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hpair : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (F i x) (anS.oX p a x))
      (chartAt ModelE p).source :=
    (F i).contMDiff.contMDiffOn.inner_bundle (anS.aXO p a)
  exact (hpair.comp (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))
    (chartAt ModelE p).symm.mapsTo).contDiffOn
theorem r7G (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
      (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {f : M → ℝ} (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) (a : Fin n) :
    fderiv ℝ (f ∘ (chartAt ModelE p).symm) z ((PiLp.basisFun 2 ℝ (Fin n)) a) =
      ∑ i, c6x g F p a i z *
        ae1 (F i) f ((chartAt ModelE p).symm z) := by
  let e : OpenPartialHomeomorph M ModelE := chartAt ModelE p
  have hx : e.symm z ∈ e.source := e.map_target hz
  have lC := anS.nzq p f hx
    ((hf (e.symm z)).mdifferentiableAt (by simp)) a
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)
      (anS.oX p a (e.symm z)) =
    fderiv ℝ (f ∘ e.symm) (e (e.symm z)) ((PiLp.basisFun 2 ℝ (Fin n)) a) at lC
  rw [e.right_inv hz] at lC
  calc
    _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)
        (anS.oX p a (e.symm z)) := lC.symm
    _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)
        (∑ i, g.inner (e.symm z) (F i (e.symm z))
          (anS.oX p a (e.symm z)) • F i (e.symm z)) :=
      congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z))
        (hF (e.symm z) (anS.oX p a (e.symm z))).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
theorem adZg (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (p : M)
    {K : Set ModelE} (hK : Qm K) (hKt : K ⊆ (chartAt ModelE p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin n) (i : iota) (z : ModelE), z ∈ K →
      |c6x g F p a i z| ≤ C := by
  classical
  have hex (ai : Fin n × iota) : ∃ c : ℝ, ∀ z ∈ K,
      |c6x g F p ai.1 ai.2 z| ≤ c := by
    obtain ⟨c, hc⟩ := hK.bddAbove_image
      ((kAW g F p ai.1 ai.2).continuousOn.abs.mono hKt)
    exact ⟨c, fun z hz => hc ⟨z, hz, rfl⟩⟩
  choose c hc using hex
  let C : ℝ := ∑ ai : Fin n × iota, max (c ai) 0
  refine ⟨C, Finset.sum_nonneg (fun ai _ => le_max_right (c ai) 0), ?_⟩
  intro a i z hz
  exact (hc (a, i) z hz).trans ((le_max_left (c (a, i)) 0).trans
    (Finset.single_le_sum (fun ai _ => le_max_right (c ai) 0) (Finset.mem_univ (a, i))))
theorem adZh (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
      (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {f : M → ℝ} (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (a : Fin n) (i : iota), |c6x g F p a i z| ≤ C) :
    (∑ a : Fin n,
      (fderiv ℝ (f ∘ (chartAt ModelE p).symm) z ((PiLp.basisFun 2 ℝ (Fin n)) a)) ^ 2) ≤
      (n : ℝ) * (Fintype.card iota : ℝ) * C ^ 2 *
        ∑ i, ae1 (F i) f ((chartAt ModelE p).symm z) ^ 2 := by
  classical
  let d : iota → ℝ := fun i => ae1 (F i) f ((chartAt ModelE p).symm z)
  have zQ : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
  have hcoeff (a : Fin n) : (∑ i, c6x g F p a i z ^ 2) ≤
      (Fintype.card iota : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _i : iota, C ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (c6x g F p a i z)) hC).mpr (hbound a i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrow (a : Fin n) :
      (fderiv ℝ (f ∘ (chartAt ModelE p).symm) z ((PiLp.basisFun 2 ℝ (Fin n)) a)) ^ 2 ≤
        (Fintype.card iota : ℝ) * C ^ 2 * ∑ i, d i ^ 2 := by
    rw [r7G g F hF p hf hz a]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => c6x g F p a i z) d).trans
        (mul_le_mul_of_nonneg_right (hcoeff a) zQ)
  calc
    _ ≤ ∑ _a : Fin n, (Fintype.card iota : ℝ) * C ^ 2 * ∑ i, d i ^ 2 :=
      Finset.sum_le_sum (fun a _ => hrow a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [d]
      ring
end PoincareMT.aw8
end
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qr M] [Qt M] [T3Space M]
  [Qe (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
  {f : M → ℝ} (hf : Qi (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  {I : Set ℝ} (hI : IsOpen I)
  (kZ : IsProperMap (I.restrictPreimage f))
  (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
include hI kZ hreg in
theorem d2J
    {t : ℝ} (ht : t ∈ I) {h : M → ℝ}
    (hh : ContinuousOn h (g.ahS hf)) :
    Integrable (h ∘ aai f (g.ahS hf) t)
      (g.awL hf (g.ahS hf) (g.atu hf) t) := by
  let := g6M (g := g) hf hI kZ hreg ht
  have oW : Qm (f ⁻¹' {t}) := by
    simpa only [Icc_self] using Poincare.bRN.dxc kZ
      (show Icc t t ⊆ I by simpa only [Icc_self, singleton_subset_iff] using ht)
  have hU : f ⁻¹' {t} ⊆ g.ahS hf := by
    intro x hx
    apply (g.cx4 hf x).mpr
    apply hreg
    rw [show f x = t from hx]
    exact ht
  have hc : Qm (univ : Set (akZ f (g.ahS hf) t)) := by
    apply (bHy f (g.ahS hf) t).isCompact_iff.mpr
    rw [image_univ, emw, inter_eq_right.mpr hU]
    exact oW
  have hh' : Continuous (h ∘ aai f (g.ahS hf) t) :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun z => z.1.2)
  simpa only [integrableOn_univ] using hh'.continuousOn.integrableOn_compact hc
variable (D : aO g)
omit [Qr M] [Qt M] [T3Space M] in
theorem emL :
    ContinuousOn (D.a3M f) (g.ahS hf) := by
  apply (D.nNR hf).mono
  intro x hx
  exact Real.sqrt_pos.mp hx
include hI kZ hreg in
theorem suV
    {t β : ℝ} (ht : t ∈ I) (hβ : 0 ≤ β)
    (hH : ∀ x, f x = t → D.a3M f x ≤ (n : ℝ) * β) :
    (∫ z, max 0 (D.a3M f (aai f (g.ahS hf) t z))
      ∂g.awL hf (g.ahS hf) (g.atu hf) t) ≤
        (n : ℝ) * β * g.aTd hf t := by
  let := g6M (g := g) hf hI kZ hreg ht
  have hi := d2J hf hI kZ hreg ht
    ((continuousOn_const (c := (0 : ℝ))).sup
      (D.emL hf))
  dsimp only [Function.comp_def] at hi
  have hbound : ∀ z : akZ f (g.ahS hf) t,
      max 0 (D.a3M f (aai f (g.ahS hf) t z)) ≤
        (n : ℝ) * β := by
    intro z
    exact max_le (mul_nonneg (Nat.cast_nonneg n) hβ) (hH _ z.2)
  have hi' := integral_mono hi (integrable_const ((n : ℝ) * β)) hbound
  simpa only [integral_const, smul_eq_mul, RiemannianMetric.aTd,
    mul_comm _ ((n : ℝ) * β)] using hi'
private theorem su9
    {H s B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hH : H ≤ B)
    (dL9 : 1 / α ≤ s) (hsup : s ≤ 1) :
    max 0 (-H) ≤ B * α - H / s := by
  have hs : 0 < s := (one_div_pos.mpr hα).trans_le dL9
  by_cases hH0 : 0 ≤ H
  · rw [max_eq_left (neg_nonpos.mpr hH0)]
    have hinv : s⁻¹ ≤ α := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hs).mpr
      have h := (div_le_iff₀ hα).mp dL9
      nlinarith
    have hquot : H / s ≤ B * α := by
      calc
        H / s = H * s⁻¹ := div_eq_mul_inv _ _
        _ ≤ H * α := mul_le_mul_of_nonneg_left hinv hH0
        _ ≤ B * α := mul_le_mul_of_nonneg_right hH hα.le
    linarith
  · have jeV : H ≤ 0 := le_of_not_ge hH0
    rw [max_eq_right (neg_nonneg.mpr jeV)]
    have hquot : H / s ≤ H := (div_le_iff₀ hs).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hsup jeV)
    have hBa : 0 ≤ B * α := mul_nonneg hB hα.le
    linarith
include hI kZ hreg in
theorem nNO
    {t α β : ℝ} (ht : t ∈ I) (hα : 0 < α) (hβ : 0 ≤ β)
    (hH : ∀ x, f x = t → D.a3M f x ≤ (n : ℝ) * β)
    (oM : ∀ x, f x = t →
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1) :
    (∫ z, max 0 (-D.a3M f (aai f (g.ahS hf) t z))
      ∂g.awL hf (g.ahS hf) (g.atu hf) t) ≤
        (n : ℝ) * α * β * g.aTd hf t - deriv (g.aTd hf) t := by
  let := g6M (g := g) hf hI kZ hreg ht
  have hHc := D.emL hf
  have hi := d2J hf hI kZ hreg ht
    ((continuousOn_const (c := (0 : ℝ))).sup hHc.neg)
  have hquot := d2J hf hI kZ hreg ht
    (hHc.div (g.cqP hf).continuousOn
      (fun x hx => ne_of_gt hx))
  dsimp only [Function.comp_def, Pi.neg_apply, Pi.div_apply] at hi hquot
  have hbound : ∀ z : akZ f (g.ahS hf) t,
      max 0 (-D.a3M f (aai f (g.ahS hf) t z)) ≤
        (n : ℝ) * α * β -
          D.a3M f (aai f (g.ahS hf) t z) /
            g.cV (aai f (g.ahS hf) t z)
              (g.gradient f (aai f (g.ahS hf) t z)) := by
    intro z
    have hs := oM _ z.2
    have h := su9 (mul_nonneg (Nat.cast_nonneg n) hβ)
      hα (hH _ z.2) hs.1 hs.2
    simpa only [aai, mul_right_comm (n : ℝ) β α] using h
  have hi' := integral_mono hi ((integrable_const ((n : ℝ) * α * β)).sub hquot) hbound
  dsimp only [Pi.sub_apply] at hi'
  rw [integral_sub (integrable_const _) hquot, integral_const,
    ← ((D.fCQ hf hI kZ hreg).2 t ht).deriv] at hi'
  simpa only [smul_eq_mul, RiemannianMetric.aTd,
    mul_comm _ ((n : ℝ) * α * β)] using hi'
end PoincareMT.aO
end
section
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uvD
    {g : RiemannianMetric n E} {H : ℂ → E} {r t : ℝ}
    {c : ℝ → E} {sigma : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c (sigma t)) (oO : ContDiff ℝ 1 sigma)
    {V : E → E} (j : Fin n)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (fq : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → H (s : ℂ) = c (sigma s))
    (ht : ‖(t : ℂ)‖ < r)
    (hV : V (H (t : ℂ)) = deriv c (sigma t))
    (hj : V (H (t : ℂ)) j ≠ 0)
    (hdiag :
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ)
      g.inner (H (t : ℂ)) (T 1) (T 1) = g.inner (H (t : ℂ)) (T I) (T I))
    (aIE :
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ)
      g.inner (H (t : ℂ)) (T 1) (T I) = 0) :
    d6H j
        (b92 H
          (fun q => bOS (cZ2 (g.inner q) (V q) j)) r (t : ℂ)) =
      b92 H
        (fun q => bOS (cZ2 (g.inner q) (V q) j)) r (t : ℂ) := by
  have hd := h4p hH ht
  have hchain := hc.hasDerivAt.scomp t
    ((oO.differentiable one_ne_zero) t).hasDerivAt
  have heq : (fun s : ℝ => H (s : ℂ)) =ᶠ[𝓝 t] c ∘ sigma := by
    filter_upwards [continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds ht)] with s hs
    exact fq s hs.le
  have hder := hd.unique (hchain.congr_of_eventuallyEq heq)
  have hcol : ∃ a : ℝ,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) (t : ℂ) 1 =
        a • V (H (t : ℂ)) := by
    refine ⟨deriv sigma t, ?_⟩
    rw [hV]
    exact hder
  exact uvH (g.inner (H (t : ℂ))) (V (H (t : ℂ)))
    _ _ j hj (g.pos (H (t : ℂ))) hcol hdiag aIE
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Complex
open scoped ContDiff Topology
namespace PoincareMT.M64
open abq ah8 amO
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uvZ
    {g : RiemannianMetric n E} (D : aO g)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {u : aW → E}
    {r : ℝ} (hr : 0 < r) (e : ℂ ≃L[ℝ] aW) (a : aW) (z : ℂ)
    (he1 : e 1 = r • EuclideanSpace.basisFun (Fin 2) ℝ 0)
    (heI : e I = EuclideanSpace.basisFun (Fin 2) ℝ 1 ∨
      e I = -EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (hu : ContDiffAt ℝ ∞ u (a + e z))
    (hB : g.jd =ᶠ[𝓝 (u (a + e z))] B)
    (heq :
      r • aco (aaZ B) u
        (fun q => fderiv ℝ u q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) (a + e z) +
      r⁻¹ • aco (aaZ B) u
        (fun q => fderiv ℝ u q (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (a + e z) = 0) :
    let H := fun w => u (a + e w)
    ahO (amD H) z = bfp D H z (amD H z) := by
  let H := fun w => u (a + e w)
  let p := a + e z
  let b0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let b1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hP : HasFDerivAt (fun w => a + e w) e.toContinuousLinearMap z :=
    e.hasFDerivAt.const_add a
  have hH : ContDiffAt ℝ ∞ H z :=
    hu.comp z (contDiffAt_const.add e.contDiff.contDiffAt)
  have hcol (v : ℂ) : fderiv ℝ H z v = fderiv ℝ u p (e v) :=
    congrArg (fun L : ℂ →L[ℝ] E => L v)
      ((hu.differentiableAt (by simp)).hasFDerivAt.comp z hP).fderiv
  have hdd (v : aW) :
      fderiv ℝ (fun q => fderiv ℝ u q v) (a + e z) v =
        fderiv ℝ (fderiv ℝ u) (a + e z) v v := by
    rw [fderiv_clm_apply ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)) (differentiableAt_const v)]
    simp
  have ahj := uv1 D hB
  have hv :
      fderiv ℝ (fderiv ℝ H) z I I = fderiv ℝ (fderiv ℝ u) p b1 b1 := by
    rw [oBf]
    rcases heI with hi | hi <;> simp only [hi, map_neg, neg_apply, neg_neg, p, b1]
  have uv2 :
      ak2.ajw D (H z) (fderiv ℝ H z I) (fderiv ℝ H z I) =
        aaZ B (u p) (fderiv ℝ u p b1) (fderiv ℝ u p b1) := by
    rw [hcol, ahj]
    rcases heI with hi | hi <;> simp only [hi, map_neg, neg_apply, neg_neg, p, b1]
  have aqO :
      r • (fderiv ℝ (fderiv ℝ u) p b0 b0 +
        aaZ B (u p) (fderiv ℝ u p b0) (fderiv ℝ u p b0)) +
      r⁻¹ • (fderiv ℝ (fderiv ℝ u) p b1 b1 +
        aaZ B (u p) (fderiv ℝ u p b1) (fderiv ℝ u p b1)) = 0 := by
    simpa only [bp4, hdd, p, b0, b1] using heq
  apply omR D hH
  rw [hv, uv2, oBf, hcol, ahj, he1]
  simp only [map_smul, smul_apply, smul_smul]
  have hh := congrArg (fun v : E => r • v) aqO
  simp only [smul_zero, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at hh
  convert! hh using 1
  module
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Poincare.Analysis.Calculus
open scoped ContDiff Topology
namespace PoincareMT.aF4
theorem yD5
    {n : ℕ} {U V K T : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hK : Qm K) (hT : Qm T)
    (hKU : K ⊆ U) (hTV : T ⊆ V)
    {A B : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    {f : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hA : ∀ᶠ k in atTop, Qj ℝ ∞ (A k) U)
    (hB : ∀ᶠ k in atTop, Qj ℝ ∞ (B k) V)
    (aUl : ax4 U A)
    (a34 : ax4 V B)
    (hAsymm : ∀ k x, x ∈ U → ∀ v w, A k x v w = A k x w v)
    (a8J : ∀ k x, x ∈ V → ∀ v w, B k x v w = B k x w v)
    (bK8 : ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ A k x v v)
    (bp7 : ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop,
      ∀ x ∈ T, ∀ v, b * ‖v‖ ^ 2 ≤ B k x v v)
    (hf : ∀ᶠ k in atTop, Qj ℝ ∞ (f k) (interior K))
    (hmap : ∀ᶠ k in atTop, MapsTo (f k) (interior K) (interior T))
    (d7 : ∀ᶠ k in atTop, ∀ x ∈ interior K, ∀ v w,
      B k (f k x) (fderiv ℝ (f k) x v) (fderiv ℝ (f k) x w) = A k x v w) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ interior K,
      ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA.and hB)
  have htail := tendsto_add_atTop_nat N
  have yEa : ax4 U (fun k ↦ A (k + N)) := by
    intro Q hQ hQU m
    obtain ⟨D, hD⟩ := aUl Q hQ hQU m
    exact ⟨D, htail.eventually hD⟩
  have j0d : ax4 V (fun k ↦ B (k + N)) := by
    intro Q hQ hQV m
    obtain ⟨D, hD⟩ := a34 Q hQ hQV m
    exact ⟨D, htail.eventually hD⟩
  obtain ⟨a, ha, bK8⟩ := bK8
  obtain ⟨b, hb, bp7⟩ := bp7
  have hbound := p5r hU hV hK hT hKU hTV
    (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1)
    (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2) yEa j0d
    (fun k ↦ hAsymm (k + N)) (fun k ↦ a8J (k + N))
    ⟨a, ha, htail.eventually bK8⟩ ⟨b, hb, htail.eventually bp7⟩
    (htail.eventually hf) (htail.eventually hmap) (htail.eventually d7)
  intro m
  obtain ⟨D, hD⟩ := hbound m
  obtain ⟨R, hR⟩ := eventually_atTop.mp hD
  refine ⟨D, ?_⟩
  filter_upwards [eventually_ge_atTop (R + N)] with k hk x hx
  have hNk : N ≤ k := (Nat.le_add_left N R).trans hk
  have hRk : R ≤ k - N := (Nat.le_sub_iff_add_le hNk).mpr hk
  simpa only [Nat.sub_add_cancel hNk] using hR (k - N) hRk x hx
end PoincareMT.aF4
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open PoincareMT.adN
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.M30
theorem yMe
    {n : ℕ}
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : ∀ i j (x : Piece U i) (y : Piece U j), ∃ C : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ C)
    {W : Set ℝ} (hW : IsOpen W) (cKv : Set.OrdConnected W)
    (hzero : (0 : ℝ) ∈ W)
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN k).metric 0).c7
          (aeT U hU (e k i)) x v v)
    (qO : ∀ i K, IsCompact K → K ⊆ W ×ˢ U i → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (e k i)) z.2) z‖ ≤ C)
    (mo : ∀ t ∈ W, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ (σ : ℕ → ℕ) (_hσ : StrictMono σ)
      (B : ℕ → ℝ × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (_hBsmooth : ∀ i, ContDiffOn ℝ ∞ (B i) (W ×ˢ U i))
      (_hBjets : ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN (σ k)).metric z.1).c7
            (aeT U hU (e (σ k) i)) z.2))
        (iteratedFDeriv ℝ m (B i)) atTop K)
      (D : ∀ i j, C(Piece U i × Piece U j, ℝ))
      (hD : ∀ i j, TendstoLocallyUniformly
        (fun k (p : Piece U i × Piece U j) =>
          dist (e (σ k) i p.1) (e (σ k) j p.2)) (D i j) atTop)
      (hbound : ∀ i j, ax4
        (Subtype.val '' overlap (fun i j => D i j) i j)
        (fun k => azr U hU
          (fun x => Function.invFun (e (σ k) j) (e (σ k) i x)))),
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let hp := fun i j x y =>
      (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
    let O := a7W hp L (fun k => he (σ k)) c hc
      (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k))
    let hO := cIh U hU hp L (fun k => he (σ k)) c hc
      (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k))
      (fun k => hsmooth (σ k)) hbound
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ (g : ℝ → ∀ i, a7w U hU i)
      (lV : ∀ t, bK7 U hU O (g t))
      (F : bY n (Quotient O.setoid) W),
      F.metric = (fun t => bof U hU O hO (g t) (lV t)) ∧
      (∀ t ∈ W, ∀ i (x : Piece U i) v w,
        (g t i).inner x v w = B i (t, x) v w) ∧
      ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((aeN (σ k)).metric z.1).c7
              (aeT U hU (e (σ k) i)) z.2))
        (iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            (F.metric z.1).c7
              (aeT U hU (O.include i)) z.2)) atTop K := by
  classical
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let A (i k : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :=
    ((aeN k).metric z.1).c7 (aeT U hU (e k i)) z.2
  have hsource (i : ℕ) : a2s (W ×ˢ U i) (A i) := by
    apply j0K
    intro z hz
    obtain ⟨a, b, _, f01, eyQ⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds hz.1)
    have hab : z.1 ∈ Ioo a b := Icc_mem_nhds_iff.mp f01
    refine ⟨Ioo a b ×ˢ U i, isOpen_Ioo.prod (hU i), ⟨hab, hz.2⟩, ?_⟩
    filter_upwards [htime a b eyQ] with k hk
    exact gLx U hU
      (hsmooth k i).contMDiff
      ((aeN k).smooth.mono (prod_mono (Ioo_subset_Icc_self.trans hk) (Subset.refl _)))
      isOpen_Ioo
  have iC7 (i : ℕ) : ax4 (U i)
      (fun k => ((aeN k).metric 0).c7
        (aeT U hU (e k i))) := by
    let Z : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    intro K hK hKU m
    have hZK : IsCompact (Z '' K) := hK.image Z.continuous
    have iC8 : Z '' K ⊆ W ×ˢ U i := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hzero, hKU hx⟩
    obtain ⟨B, hB⟩ := qO i (Z '' K) hZK iC8 m
    refine ⟨B * ∏ _ : Fin m, ‖Z‖, ?_⟩
    filter_upwards [hB, hsource i (Z '' K) hZK iC8] with k hk ⟨V, hV, hZV, hfd⟩ x hx
    have hs : ContDiffAt ℝ ∞ (A i k) (Z x) :=
      hfd.contDiffAt (hV.mem_nhds (hZV (mem_image_of_mem Z hx)))
    change ‖iteratedFDeriv ℝ m (A i k ∘ Z) x‖ ≤ _
    rw [dyJ Z hs m]
    exact ((iteratedFDeriv ℝ m (A i k) (Z x)).norm_compContinuousLinearMap_le
      (fun _ : Fin m => Z)).trans
        (mul_le_mul_of_nonneg_right (hk (Z x) (mem_image_of_mem Z hx))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  obtain ⟨σ, hσ, B, aHj, bfJ⟩ :=
    g5M
      (X := fun _ => ℝ × EuclideanSpace ℝ (Fin n))
      (Y := fun _ => EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Ω := fun i => W ×ˢ U i)
      (fun i => hW.prod (hU i)) A hsource qO
  obtain ⟨τ, hτ, D, hD⟩ := fNU (fun k => e (σ k)) L
    (fun k => he (σ k)) (fun i j x y => by
      obtain ⟨C, hC⟩ := hb i j x y
      exact ⟨C, fun k => hC (σ k)⟩)
  let ρ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  have iC9 : ∀ i, ax4 (U i)
      (fun k => ((aeN (ρ k)).metric 0).c7
        (aeT U hU (e (ρ k) i))) := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := iC7 i K hK hKU m
    exact ⟨C, hρ.tendsto_atTop.eventually hC⟩
  have fpE : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN (ρ k)).metric 0).c7
          (aeT U hU (e (ρ k) i)) x v v := by
    intro i K hK hKU
    obtain ⟨a, ha, hbound⟩ := aBS i K hK hKU
    exact ⟨a, ha, hρ.tendsto_atTop.eventually hbound⟩
  have hbound := ePb U hU
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
    (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) (fun k => (aeN (ρ k)).metric 0)
    iC9 fpE
  have iDa : ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A i (ρ k))) (iteratedFDeriv ℝ m (B i)) atTop K := by
    intro i m K hK hKU V hV
    exact hτ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV)
  refine ⟨ρ, hρ, B, aHj, iDa, D, hD, hbound, ?_⟩
  apply yL5 U hU (fun k => e (ρ k)) D
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
    (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) hbound hW cKv hzero
    (fun k => aeN (ρ k)) (fun a b hab => hρ.tendsto_atTop.eventually (htime a b hab))
    B aHj iDa
  intro t ht i x hx
  obtain ⟨a, ha, hpos⟩ := mo t ht i x hx
  exact ⟨a, ha, hρ.tendsto_atTop.eventually hpos⟩
end PoincareMT.M30
end
section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bvZ
variable (F : bvZ) {c : ℝ}
  (jg : ∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
    (F.metric t).inner x v w = (c - 2 * t) * (ady 2).inner x v w)
  {f : aZ × ℝ → aZ × ℝ}
  (d7 : ∀ t ≤ 0, ∀ p (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
    F.bmR t (f p)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p w) =
        F.bmR t p v w)
include F jg d7
theorem lD3
    (p : aZ × ℝ) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    let v' := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p v
    let w' := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p w
    (ady 2).inner (f p).1 v'.1 w'.1 =
        (ady 2).inner p.1 v.1 w.1 ∧
      v'.2 * w'.2 = v.2 * w.2 := by
  have h0 := d7 0 le_rfl p v w
  have h1 := d7 (-1) (by norm_num) p v w
  simp only [bmR, jg 0 le_rfl, jg (-1) (by norm_num)] at h0 h1
  dsimp only
  have hs : (ady 2).inner (f p).1
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p v).1
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p w).1 =
        (ady 2).inner p.1 v.1 w.1 := by nlinarith
  refine ⟨hs, ?_⟩
  rw [hs] at h0
  linarith
theorem pcI
    (p : aZ × ℝ) (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
    (v.1 = 0 →
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p v).1 = 0) ∧
    (v.2 = 0 →
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p v).2 = 0) := by
  obtain ⟨hs, hl⟩ := F.lD3 jg d7 p v v
  constructor
  · intro hv
    rw [hv] at hs
    simp only [map_zero] at hs
    by_contra hn
    exact ((ady 2).pos _ _ hn).ne' hs
  · intro hv
    rw [hv, zero_mul] at hl
    exact mul_self_eq_zero.mp hl
theorem pcJ
    (hf : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f) :
    (∀ s : aZ, ∀ z : ℝ,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun a => (f (s, a)).1) z = 0) ∧
    (∀ z : ℝ, ∀ s : aZ,
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun a => (f (a, z)).2) s = 0) := by
  constructor
  · intro s z
    have hi : Qi 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun a : ℝ => (s, a)) := contMDiff_const.prodMk contMDiff_id
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Prod.fst ∘ (f ∘ fun a : ℝ => (s, a))) z = 0
    rw [mfderiv_comp z mdifferentiableAt_fst ((hf.comp hi).mdifferentiable (by simp) z),
      mfderiv_comp z (hf.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) z),
      mfderiv_fst, mfderiv_prod_right]
    apply ContinuousLinearMap.ext
    intro a
    exact (F.pcI jg d7 (s, z) (0, a)).1 rfl
  · intro z s
    have hi : Qi (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun a : aZ => (a, z)) := contMDiff_id.prodMk contMDiff_const
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Prod.snd ∘ (f ∘ fun a : aZ => (a, z))) s = 0
    rw [mfderiv_comp s mdifferentiableAt_snd ((hf.comp hi).mdifferentiable (by simp) s),
      mfderiv_comp s (hf.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) s),
      mfderiv_snd, mfderiv_prod_left]
    apply ContinuousLinearMap.ext
    intro a
    exact (F.pcI jg d7 (s, z) (a, 0)).2 rfl
theorem pcF
    (hf : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f) :
    ∃ a : aZ → aZ, ∃ b : ℝ → ℝ,
      Qi (𝓡 2) (𝓡 2) ∞ a ∧ Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ b ∧
      ∀ s z, f (s, z) = (a s, b z) := by
  classical
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s0 : aZ := Classical.arbitrary _
  have he : Qi (𝓡 2) (𝓡 3) ∞
      (fun s : aZ => (s : Qa ℝ (Fin 3))) := contMDiff_coe_sphere
  have fO (s : aZ) (z : ℝ) : (f (s, z)).1 = (f (s, 0)).1 := by
    apply Subtype.ext
    have hh : Qi 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun a : ℝ => (f (s, a)).1) :=
      (hf.comp (contMDiff_const.prodMk contMDiff_id)).fst
    apply jei ((he.comp hh).mdifferentiable (by simp)) _ z 0
    intro a
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      ((fun b : aZ => (b : Qa ℝ (Fin 3))) ∘
        (fun b : ℝ => (f (s, b)).1)) a = 0
    rw [mfderiv_comp a (he.mdifferentiable (by simp) _) (hh.mdifferentiable (by simp) a),
      (F.pcJ jg d7 hf).1]
    exact ContinuousLinearMap.comp_zero _
  have kJ (s : aZ) (z : ℝ) : (f (s, z)).2 = (f (s0, z)).2 := by
    apply jei
      (((hf.comp (contMDiff_id.prodMk contMDiff_const)).snd).mdifferentiable (by simp))
      ((F.pcJ jg d7 hf).2 z) s s0
  exact ⟨fun s => (f (s, 0)).1, fun z => (f (s0, z)).2,
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).fst,
    (hf.comp (contMDiff_const.prodMk contMDiff_id)).snd,
    fun s z => Prod.ext (fO s z) (kJ s z)⟩
theorem wbp
    (a : aZ → aZ) (b : ℝ → ℝ)
    (ha : Qi (𝓡 2) (𝓡 2) ∞ a) (hb : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ b)
    (xg : ∀ s z, f (s, z) = (a s, b z))
    (s : aZ) (v w : Qb (𝓡 2) s) :
    (ady 2).inner (a s) (mfderiv (𝓡 2) (𝓡 2) a s v)
      (mfderiv (𝓡 2) (𝓡 2) a s w) = (ady 2).inner s v w := by
  have hfun : f = Prod.map a b := funext fun ⟨s, z⟩ => xg s z
  have h := (F.lD3 jg d7
    (s, 0) (v, 0) (w, 0)).1
  rw [hfun, mfderiv_prodMap (ha.mdifferentiable (by simp) s)
    (hb.mdifferentiable (by simp) 0)] at h
  exact h
theorem pcH
    (a : aZ → aZ) (b : ℝ → ℝ)
    (ha : Qi (𝓡 2) (𝓡 2) ∞ a) (hb : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ b)
    (xg : ∀ s z, f (s, z) = (a s, b z)) (z : ℝ) : deriv b z ^ 2 = 1 := by
  let s : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfun : f = Prod.map a b := funext fun ⟨s, z⟩ => xg s z
  have h := (F.lD3 jg d7
    (s, z) (0, 1) (0, 1)).2
  rw [hfun, mfderiv_prodMap (ha.mdifferentiable (by simp) s)
    (hb.mdifferentiable (by simp) z)] at h
  let db : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) b z
  have hdb : db 1 = deriv b z := by
    dsimp only [db]
    rw [mfderiv_eq_fderiv]
    rfl
  change db 1 * db 1 = 1 * 1 at h
  rw [hdb] at h
  nlinarith
end PoincareMT.bvZ
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
theorem bfL (q : aZ) :
    (chartAt (Qa ℝ (Fin 2)) q).target = univ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  change (stereographic' 2 (-q)).target = univ
  exact stereographic'_target (-q)
private theorem wjN (q : aZ) :
    Qi (𝓡 2) (𝓡 2) ∞ (chartAt (Qa ℝ (Fin 2)) q).symm := by
  have h : Qq (𝓡 2) (𝓡 2) ∞
      (chartAt (Qa ℝ (Fin 2)) q).symm
      (chartAt (Qa ℝ (Fin 2)) q).target := contMDiffOn_chart_symm
  rw [bfL] at h
  exact contMDiffOn_univ.mp h
private theorem wjO (q : aZ)
    (x : Qa ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2)
      (chartAt (Qa ℝ (Fin 2)) q).symm x) := by
  have hx : x ∈ (extChartAt (𝓡 2) q).target := by
    simp [bfL]
  simpa only [mfld_simps] using
    (isInvertible_mfderivWithin_extChartAt_symm hx).injective
private theorem pgg
    (u : ℝ) (q : aZ) (p : n6) (a b : Fin 3) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b =
      2 * (1 - u) * (ady 2).inner
        ((chartAt (Qa ℝ (Fin 2)) q).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1
          (oK a).1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1
          (oK b).1) +
        (oK a).2 * (oK b).2 := by
  rfl
theorem a22 (u : ℝ) (q : aZ) (a b : Fin 3) :
    Qn ℝ ∞ (fun p =>
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b) := by
  have h (v w : Qa ℝ (Fin 2)) : Qn ℝ ∞ (fun x =>
      (ady 2).inner ((chartAt (Qa ℝ (Fin 2)) q).symm x)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm x v)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm x w)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (ady 2).faQ
      (wjN q x) v w
  simp_rw [pgg]
  exact (contDiff_const.mul ((h _ _).comp contDiff_fst)).add contDiff_const
theorem fSJ {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p).det ≠ 0 := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let A := mfderiv (𝓡 2) (𝓡 2) c.symm p.1
  let H : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
    (ady 2).inner (c.symm p.1)
      (A (EuclideanSpace.basisFun (Fin 2) ℝ a))
      (A (EuclideanSpace.basisFun (Fin 2) ℝ b))
  have hH : H.det ≠ 0 := (ady 2).jjf
    (c.symm p.1) A.toLinearMap (wjO q p.1)
  have heq : (ab6 u c p).det = (2 * (1 - u)) ^ 2 * H.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [c, pgg, oK, H, A]
    ring
  rw [heq]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hu.ne'))) hH
private theorem ina
    {E : Type*} [Qd E] [Qk ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ∀ a b, Qn ℝ ∞ (fun x => A x a b)) :
    Qn ℝ ∞ (fun x => (A x).det) := by
  have heq : (fun x => (A x).det) = fun x =>
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def]
  rw [heq]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA (σ i) i)
private theorem lDi
    {E : Type*} [Qd E] [Qk ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ∀ a b, Qn ℝ ∞ (fun x => A x a b))
    (hdet : ∀ x, (A x).det ≠ 0) (a b : ι) :
    Qn ℝ ∞ (fun x => (A x)⁻¹ a b) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  apply ((ina hA).inv hdet).mul
  apply ina
  intro i j
  by_cases hi : i = b
  · subst i
    simpa only [Matrix.updateRow_self] using
      (contDiff_const (c := (Pi.single a (1 : ℝ) : ι → ℝ) j) :
        Qn ℝ ∞ (fun _ : E => (Pi.single a (1 : ℝ) : ι → ℝ) j))
  · simpa only [Matrix.updateRow_ne hi] using hA i j
theorem lFx {u : ℝ} (hu : u < 1)
    (q : aZ) (a b : Fin 3) :
    Qn ℝ ∞ (fun p =>
      (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹ a b) :=
  lDi (a22 u q)
    (fSJ hu q) a b
theorem bqS {u : ℝ} (hu : u < 1)
    (q : aZ) (a b d : Fin 3) :
    Qn ℝ ∞ (fun p =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d) := by
  have hd (i j k : Fin 3) : Qn ℝ ∞ (fun p =>
      fderiv ℝ (fun z => ab6 u
        (chartAt (Qa ℝ (Fin 2)) q) z i j) p
        (oK k)) :=
    ((a22 u q i j).fderiv_right (by simp)).clm_apply contDiff_const
  unfold akc
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    (lFx hu q a j).mul ((hd d j b).add (hd b j d) |>.sub (hd b d j)))
end PoincareMT
end
section
noncomputable section
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT
def eR7 (R r₀ : ℝ) (hR : 0 < R) : ℝ ≃ₘ[ℝ] ℝ where
  toFun r := r₀ + r / Real.sqrt R
  invFun r := (r - r₀) * Real.sqrt R
  left_inv r := by
    dsimp
    field_simp [(Real.sqrt_pos.mpr hR).ne']
    ring
  right_inv r := by
    dsimp
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hR).ne']
    ring
  contMDiff_toFun := (contDiff_const.add (contDiff_id.div_const _)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).mul contDiff_const).contMDiff
theorem jJU (R r₀ : ℝ) (hR : 0 < R)
    (r v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (eR7 R r₀ hR) r v =
      v / Real.sqrt R := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => r₀ + t / Real.sqrt R) r v = _
  have hd : Qu (fun t : ℝ => r₀ + t / Real.sqrt R) (1 / Real.sqrt R) r :=
    ((hasDerivAt_id r).div_const (Real.sqrt R)).const_add r₀
  rw [hd.hasFDerivAt.fderiv]
  simp [div_eq_mul_inv]
variable {C : Type u} [Qc C]
  [Qe (Qa ℝ (Fin 2)) C] [Qf (𝓡 2) ∞ C]
  {M : Type v} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
def jKx
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (R : ℝ) (hR : 0 < R) (p : M) :
    e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M :=
  (a.prodCongr (eR7 R (e.symm p).2 hR)).trans e
omit [Qf (𝓡 2) ∞ C] [Qf (𝓡 3) ∞ M] in
@[simp] theorem ae6I
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (R : ℝ) (hR : 0 < R) (p : M) (z : e8) :
    jKx a e R hR p z =
      e (a z.1, (e.symm p).2 + z.2 / Real.sqrt R) := rfl
theorem pgh
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 2 C)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (ad7 : ∀ (z : C × ℝ) (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          h.inner z.1 v.1 w.1 + v.2 * w.2)
    {R : ℝ} (hR : 0 < R) (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C)
    (aaW : ∀ (x : aZ) (v w : Qb (𝓡 2) x),
      R * h.inner (a x) (mfderiv (𝓡 2) (𝓡 2) a x v)
        (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
    (p : M) :
    ∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
      (q : aZ),
      (∀ z, Φ z = e (a z.1, (e.symm p).2 + z.2 / Real.sqrt R)) ∧
      q = a.symm (e.symm p).1 ∧ Φ (q, 0) = p ∧
      (fun z v w => R * oP g Φ z v w) =
        ada 0 := by
  let ℓ := eR7 R (e.symm p).2 hR
  let b := a.prodCongr ℓ
  let Φ := jKx a e R hR p
  refine ⟨Φ, a.symm (e.symm p).1, fun z => rfl, rfl, ?_, ?_⟩
  · change e (a (a.symm (e.symm p).1), (e.symm p).2 + 0 / Real.sqrt R) = p
    rw [a.apply_symm_apply, zero_div, add_zero, Prod.mk.eta, e.apply_symm_apply]
  · funext z v w
    have hdb (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
          (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map a ℓ) z v = _
      rw [mfderiv_prodMap (a.mdifferentiable (by simp) _)
        (ℓ.mdifferentiable (by simp) _)]
      change (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ z.2 v.2) = _
      rw [jJU]
    have hdΦ (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z)
            (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (e ∘ b) z v = _
      rw [mfderiv_comp z (e.mdifferentiable (by simp) _) (b.mdifferentiable (by simp) _)]
      exact congrArg (fun t => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z) t) (hdb v)
    change R * g.inner (Φ z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z w) = _
    rw [hdΦ, hdΦ]
    change R * g.inner (e (b z)) _ _ = _
    rw [ad7]
    change R * (h.inner (a z.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1) +
        (v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = _
    rw [mul_add, aaW]
    have w8 : R * ((v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = v.2 * w.2 := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hR.le]
      exact mul_div_cancel₀ _ hR.ne'
    rw [w8]
    simp only [ada, sub_zero, mul_one]
    rfl
end PoincareMT
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT
local instance : Qe n6 e8 :=
  prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
def a6J :
    Bundle.ContMDiffRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      n6 (aiK : e8 → Type _) :=
  RiemannianMetric.product
    (ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
      2 (by norm_num)) RiemannianMetric.jjk
@[simp] theorem b6z (z : e8)
    (v w : aiK z) :
    a6J.inner z v w = ada 0 z v w := by
  rw [a6J, RiemannianMetric.kNY, a0l]
  simp only [Poincare.Geometry.Riemannian.akh.buU,
    RiemannianMetric.a8E, ada,
    sub_zero, mul_one]
  change _ + inner ℝ v.2 w.2 = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring
def aLm :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ e8 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  refine { toEquiv := Equiv.refl _
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · change ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (id : e8 → _)
    rw [← modelWithCornersSelf_prod]
    exact Poincare.Manifold.jd1 (M := e8)
      (RiemannianMetric.alu 2)
  · change ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (id : e8 → _)
    rw [← modelWithCornersSelf_prod]
    exact Poincare.Manifold.jd2 (M := e8)
      (RiemannianMetric.alu 2)
def aHr :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    RiemannianMetric 3 e8 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := aLm
  apply RiemannianMetric.Induced.aOU a6J e.symm
    e.symm.contMDiff
  intro x
  have hh := mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) (e.symm x))
    (e.symm.contMDiff.mdifferentiable (by simp) x)
  have hid : (e : e8 → e8) ∘ e.symm = id :=
    funext e.apply_symm_apply
  rw [hid, mfderiv_id] at hh
  exact Function.LeftInverse.injective (fun v => (congrArg (fun L => L v) hh).symm)
theorem d73 :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    let e := aLm
    ∀ (z : e8) (v w : aiK z),
      aHr.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
      ada 0 z v w := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := aLm
  dsimp only
  intro z v w
  have hh := mfderiv_comp z (e.symm.contMDiff.mdifferentiable (by simp) (e z))
    (e.contMDiff.mdifferentiable (by simp) z)
  have hid : (e.symm : e8 → e8) ∘ e = id :=
    funext e.symm_apply_apply
  rw [hid, mfderiv_id] at hh
  change a6J.inner (e.symm (e z))
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v))
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w)) = _
  have hv := congrArg (fun L => L v) hh
  have hw := congrArg (fun L => L w) hh
  change v = mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v) at hv
  change w = mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.symm (e z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) at hw
  rw [← hv, ← hw, e.symm_apply_apply, b6z]
theorem lFP :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ (z : e8) (v w : TangentSpace (𝓡 3) z),
      aHr.inner z v w = ada 0 z
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) aLm.symm z v)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) aLm.symm z w) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  intro z v w
  exact b6z z _ _
end PoincareMT
end
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem zlV
    {n : ℕ}
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : ∀ i j (x : Piece U i) (y : Piece U j), ∃ C : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ C)
    {T : ℝ} (hT : 0 < T) {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN k).metric 0).c7
          (aeT U hU (e k i)) x v v)
    (qO : ∀ i K, IsCompact K → K ⊆ Iio T ×ˢ U i → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (e k i)) z.2) z‖ ≤ C)
    (mo : ∀ t ∈ Iio T, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ (σ : ℕ → ℕ) (_hσ : StrictMono σ)
      (B : ℕ → ℝ × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (_hBsmooth : ∀ i, ContDiffOn ℝ ∞ (B i) (Iio T ×ˢ U i))
      (_hBjets : ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN (σ k)).metric z.1).c7
            (aeT U hU (e (σ k) i)) z.2))
        (iteratedFDeriv ℝ m (B i)) atTop K)
      (D : ∀ i j, C(Piece U i × Piece U j, ℝ))
      (hD : ∀ i j, TendstoLocallyUniformly
        (fun k (p : Piece U i × Piece U j) =>
          dist (e (σ k) i p.1) (e (σ k) j p.2)) (D i j) atTop)
      (hbound : ∀ i j, ax4
        (Subtype.val '' overlap (fun i j => D i j) i j)
        (fun k => azr U hU
          (fun x => Function.invFun (e (σ k) j) (e (σ k) i x)))),
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let hp := fun i j x y =>
      (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
    let O := a7W hp L (fun k => he (σ k)) c hc
      (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k))
    let hO := cIh U hU hp L (fun k => he (σ k)) c hc
      (fun k => jG (σ k)) (fun k => hopen (σ k)) (fun k => hconn (σ k))
      (fun k => hsmooth (σ k)) hbound
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ (g : ℝ → ∀ i, a7w U hU i)
      (lV : ∀ t, bK7 U hU O (g t))
      (F : bY n (Quotient O.setoid) (Iio T)),
      F.metric = (fun t => bof U hU O hO (g t) (lV t)) ∧
      ∀ t ∈ Iio T, ∀ i (x : Piece U i) v w,
        (g t i).inner x v w = B i (t, x) v w := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let A (i k : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin n)) :=
    ((aeN k).metric z.1).c7 (aeT U hU (e k i)) z.2
  have hsource (i : ℕ) : a2s (Iio T ×ˢ U i) (A i) := by
    apply j0K
    intro z hz
    have hzT : z.1 < T := hz.1
    let a := z.1 - 1
    let b := (z.1 + T) / 2
    have ha : a < z.1 := by dsimp [a]; linarith
    have hzb : z.1 < b := by dsimp [b]; linarith
    have hb : b < T := by dsimp [b]; linarith
    refine ⟨Ioo a b ×ˢ U i, isOpen_Ioo.prod (hU i), ⟨⟨ha, hzb⟩, hz.2⟩, ?_⟩
    filter_upwards [htime a b hb] with k hk
    exact gLx U hU
      (hsmooth k i).contMDiff
      ((aeN k).smooth.mono (prod_mono (Ioo_subset_Icc_self.trans hk) (Subset.refl _)))
      isOpen_Ioo
  have iC7 (i : ℕ) : ax4 (U i)
      (fun k => ((aeN k).metric 0).c7
        (aeT U hU (e k i))) := by
    let Z : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    intro K hK hKU m
    have hZK : IsCompact (Z '' K) := hK.image Z.continuous
    have iC8 : Z '' K ⊆ Iio T ×ˢ U i := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hT, hKU hx⟩
    obtain ⟨B, hB⟩ := qO i (Z '' K) hZK iC8 m
    refine ⟨B * ∏ _ : Fin m, ‖Z‖, ?_⟩
    filter_upwards [hB, hsource i (Z '' K) hZK iC8] with k hk ⟨V, hV, hZV, hfd⟩ x hx
    have hs : ContDiffAt ℝ ∞ (A i k) (Z x) :=
      hfd.contDiffAt (hV.mem_nhds (hZV (mem_image_of_mem Z hx)))
    change ‖iteratedFDeriv ℝ m (A i k ∘ Z) x‖ ≤ _
    rw [dyJ Z hs m]
    exact ((iteratedFDeriv ℝ m (A i k) (Z x)).norm_compContinuousLinearMap_le
      (fun _ : Fin m => Z)).trans
        (mul_le_mul_of_nonneg_right (hk (Z x) (mem_image_of_mem Z hx))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  obtain ⟨σ, hσ, B, aHj, bfJ⟩ :=
    g5M
      (X := fun _ => ℝ × EuclideanSpace ℝ (Fin n))
      (Y := fun _ => EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Ω := fun i => Iio T ×ˢ U i)
      (fun i => isOpen_Iio.prod (hU i)) A hsource qO
  obtain ⟨τ, hτ, D, hD⟩ := fNU (fun k => e (σ k)) L
    (fun k => he (σ k)) (fun i j x y => by
      obtain ⟨C, hC⟩ := hb i j x y
      exact ⟨C, fun k => hC (σ k)⟩)
  let ρ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  have iC9 : ∀ i, ax4 (U i)
      (fun k => ((aeN (ρ k)).metric 0).c7
        (aeT U hU (e (ρ k) i))) := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := iC7 i K hK hKU m
    exact ⟨C, hρ.tendsto_atTop.eventually hC⟩
  have fpE : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN (ρ k)).metric 0).c7
          (aeT U hU (e (ρ k) i)) x v v := by
    intro i K hK hKU
    obtain ⟨a, ha, hbound⟩ := aBS i K hK hKU
    exact ⟨a, ha, hρ.tendsto_atTop.eventually hbound⟩
  have hbound := ePb U hU
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
    (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) (fun k => (aeN (ρ k)).metric 0)
    iC9 fpE
  have iDa : ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A i (ρ k))) (iteratedFDeriv ℝ m (B i)) atTop K := by
    intro i m K hK hKU V hV
    exact hτ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV)
  refine ⟨ρ, hρ, B, aHj, iDa, D, hD, hbound, ?_⟩
  apply zl2 U hU (fun k => e (ρ k)) D
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
    (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) hbound hT
    (fun k => aeN (ρ k)) (fun a b hb => hρ.tendsto_atTop.eventually (htime a b hb))
    B aHj iDa
  intro t ht i x hx
  obtain ⟨a, ha, hpos⟩ := mo t ht i x hx
  exact ⟨a, ha, hρ.tendsto_atTop.eventually hpos⟩
end PoincareMT.adN
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI.Bootstrap
variable (E V : Type*) [Qd E] [Qk ℝ E]
  [Qd V] [Qk ℝ V]
abbrev Jet (n : ℕ) := (j : Fin (n + 1)) → E [×(j : ℕ)]→L[ℝ] V
variable {E V}
noncomputable def ah6 (n : ℕ) (f : ℝ × E → V) (z : ℝ × E) : Jet E V n :=
  fun j => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2
noncomputable def truncate (n : ℕ) : Jet E V (n + 1) →L[ℝ] Jet E V n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc
noncomputable def shift (n : ℕ) : Jet E V (n + 1) →L[ℝ] (E →L[ℝ] Jet E V n) :=
  (ContinuousLinearMap.piEquivL ℝ E (fun j : Fin (n + 1) => E [×(j : ℕ)]→L[ℝ] V)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((j : ℕ) + 1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj j.succ))
@[simp] theorem jPm (n : ℕ) (f : ℝ × E → V) (z : ℝ × E) :
    truncate n (ah6 n.succ f z) = ah6 n f z := rfl
@[simp] theorem shift_apply (n : ℕ) (a : Jet E V (n + 1)) (v : E)
    (j : Fin (n + 1)) :
    shift (E := E) (V := V) n a v j =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((j : ℕ) + 1) => E) V)
        (a j.succ) v := rfl
theorem cl0 {f : ℝ × E → V} {J : Set ℝ} {U : Set E}
    (hf : Qj ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U) (n : ℕ) :
    Qj ℝ ∞ (ah6 n f) (J ×ˢ U) := by
  apply contDiffOn_pi.mpr
  intro j
  exact aaI.cl0 hf hJ hU j
theorem zmR (n : ℕ) (f : ℝ × E → V) (t : ℝ) (x : E)
    (hf : Qh ℝ ∞ (fun y => f (t, y)) x) :
    fderiv ℝ (fun y => ah6 n f (t, y)) x =
      shift (E := E) (V := V) n (ah6 (n + 1) f (t, x)) := by
  have hd (j : Fin (n + 1)) :
      Ql ℝ (iteratedFDeriv ℝ (j : ℕ) (fun y => f (t, y))) x :=
    (hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)).differentiableAt (by simp)
  change fderiv ℝ (fun y (j : Fin (n + 1)) =>
    iteratedFDeriv ℝ (j : ℕ) (fun y => f (t, y)) y) x = _
  rw [fderiv_pi hd]
  apply ContinuousLinearMap.ext
  intro v
  funext j
  change fderiv ℝ (iteratedFDeriv ℝ (j : ℕ) (fun y => f (t, y))) x v = _
  rw [shift_apply]
  change _ = (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin ((j : ℕ) + 1) => E) V)
      (iteratedFDeriv ℝ ((j : ℕ) + 1) (fun y => f (t, y)) x) v
  rw [iteratedFDeriv_succ_eq_comp_left]
  simp
theorem lNY (n : ℕ) (f : ℝ × E → V) (t : ℝ) (x : E)
    (hf : Qh ℝ ∞ (fun y => f (t, y)) x) :
    HasFDerivAt (fun y => ah6 n f (t, y))
      (shift (E := E) (V := V) n (ah6 (n + 1) f (t, x))) x := by
  rw [← zmR n f t x hf]
  have hd (j : Fin (n + 1)) :
      Ql ℝ (iteratedFDeriv ℝ (j : ℕ) (fun y => f (t, y))) x :=
    (hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)).differentiableAt (by simp)
  exact (differentiableAt_pi.mpr hd).hasFDerivAt
end PoincareMT.aaI.Bootstrap
end
section
noncomputable section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {n : ℕ} {T' T : ℝ} (S : auw n T' T)
local instance (k : ℕ) : Qc (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance (k : ℕ) : Qe (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance (k : ℕ) : Qf (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance (k : ℕ) : MetricSpace (S.carrier k).carrier :=
  (S.carrier k).aTE ((S.flow k).w9 0)
theorem zm2
    (hT : T' < 0 ∧ 0 < T)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (e : ∀ k i, Piece U i → (S.carrier k).carrier)
    (D : ∀ i j, C(Piece U i × Piece U j, ℝ))
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {i₀ : ℕ} (p : Piece U i₀) (hbase : ∀ k, e k i₀ p = (S.flow k).base)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (B : ℕ → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (Ioo T' T ×ˢ U i))
    (bfJ : ∀ i m K, IsCompact K → K ⊆ Ioo T' T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((S.flow k).flow.metric z.1).c7
          (aeT U hU (e k i)) z.2))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    (mo : ∀ t ∈ Ioo T' T, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ G : adL S,
      G.f9.aio (G.m4.w9 0) := by
  classical
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hconn : ∀ k (q : (S.carrier k).carrier) r, IsPreconnected (ball q r) := by
    intro k q r
    rw [d5.dDV]
    exact ((S.flow k).w9 0).isPreconnected_ball q r
  let hp := fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L he c hc jG hopen hconn
  let hO := cIh U hU hp L he c hc jG hopen hconn hsmooth hbound
  let hclosed := eO9 hp L he c hc jG hopen hconn
  let := atE U hU O
  let := aQU U hU O hO
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, σ, hσ,
      f, hf, akM, a0E, alQ⟩ :=
    ivm U hU hD L he c hc jG
      hopen hconn hsmooth hbound p hcover
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have bfK (i : ℕ) : TendstoLocallyUniformlyOn
      (fun k z => ((S.flow k).flow.metric z.1).c7
        (aeT U hU (e k i)) z.2)
      (B i) atTop (Ioo T' T ×ˢ U i) :=
    aF4.ckD
      (isOpen_Ioo.prod (hU i)) (bfJ i 0)
  have iC6 : ∀ t ∈ Ioo T' T, ∀ i, TendstoLocallyUniformlyOn
      (fun k => ((S.flow k).flow.metric t).c7
        (aeT U hU (e k i)))
      (fun x => B i (t, x)) atTop (U i) := by
    intro t ht i
    exact (bfK i).comp (fun x => (t, x)) (fun _ hx => ⟨ht, hx⟩)
      (continuous_const.prodMk continuous_id).continuousOn
  obtain ⟨ayB, lV, hcoeff, acg, _⟩ :=
    mfv U hU hp L he c hc jG
      hopen hconn hsmooth 0 hT (fun k => (S.flow k).flow.metric) B iC6
      aHj mo hbound
  have hlocal : ∀ i, ∃ F : bY n (Piece U i) (Ioo T' T),
      F.metric = fun t => ayB t i := by
    intro i
    exact ivl U hU isOpen_Ioo
      (fun k => (S.flow k).flow) i (fun k => e k i) (fun k => hsmooth k i)
      (fun t => ayB t i) (acg i) (B i) (fun t ht => hcoeff t ht i) (bfJ i)
  choose aGh cbN using hlocal
  obtain ⟨FQ, hFQ⟩ := mfw U hU O hO
    ayB lV aGh cbN
  let C := O.cl1 U hU hO hclosed
  let F : anZ n T' T C :=
    { base := O.include i₀ p
      flow := FQ
      e6 := C.cg9 (FQ.metric 0)
      dDG := fun _ _ => (1, 0)
      eSJ := fun _ _ => rfl
      dpn := fun _ _ => rfl }
  have c0W := zm3
    U hU O hO hE a4k a1g f (fun k => (hf k).2.1)
    L (fun k => he (σ k)) c hc (fun k => jG (σ k))
    (fun k => hopen (σ k)) (fun k => hconn (σ k)) (fun k => hsmooth (σ k))
    akM a0E (Ioo T' T) isOpen_Ioo
    (fun k => (S.flow (σ k)).flow.metric) (fun k => (S.flow (σ k)).flow.smooth)
    B aHj (fun i m K hK hKU u hu =>
      hσ.tendsto_atTop.eventually (bfJ i m K hK hKU u hu))
  let G₀ := mfL U hU O hO hclosed
    (fun k => S.flow (σ k)) F ayB lV hFQ hE hEc hEK a4k a1g
    f (fun k => (hf k).1) (fun k => (hf k).2.1) hEp
    (fun k => (hf k).2.2.trans (hbase (σ k))) B
    (fun i => (aHj i).continuousOn) hcoeff c0W
  let G : adL S := G₀.c2f hσ
  refine ⟨G, G.mfM hT ?_⟩
  intro A hA
  obtain ⟨j, hj⟩ := alQ A hA
  refine ⟨j, hj.mono fun k hk x hx => ?_⟩
  have hx' := hk x hx
  rw [hbase (σ k)] at hx'
  exact hx'
theorem zm4
    (hT : T' < 0 ∧ 0 < T)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (e : ∀ k i, Piece U i → (S.carrier k).carrier)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : ∀ i j (x : Piece U i) (y : Piece U j), ∃ C : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ C)
    {i₀ : ℕ} (p : Piece U i₀) (hbase : ∀ k, e k i₀ p = (S.flow k).base)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric 0).c7
          (aeT U hU (e k i)) x v v)
    (qO : ∀ i K, IsCompact K → K ⊆ Ioo T' T ×ˢ U i → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            (aeT U hU (e k i)) z.2) z‖ ≤ C)
    (mo : ∀ t ∈ Ioo T' T, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ G : adL S,
      G.f9.aio (G.m4.w9 0) := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hsource (i k : ℕ) : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((S.flow k).flow.metric z.1).c7
          (aeT U hU (e k i)) z.2) (Ioo T' T ×ˢ U i) :=
    gLx U hU
      (hsmooth k i).contMDiff (S.flow k).flow.smooth isOpen_Ioo
  have iC7 (i : ℕ) : ax4 (U i)
      (fun k => ((S.flow k).flow.metric 0).c7
        (aeT U hU (e k i))) :=
    zm5
      (U := Ioo T' T ×ˢ U i) (Ω := U i)
      (f := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
          (aeT U hU (e k i)) z.2)
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
      (isOpen_Ioo.prod (hU i)) (fun _ hx => ⟨hT, hx⟩) (hsource i) (qO i)
  obtain ⟨σ, hσ, B, aHj, bfJ⟩ :=
    dPG
      (E := fun _ => ℝ × EuclideanSpace ℝ (Fin n))
      (F := fun _ => EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Ω := fun i => Ioo T' T ×ˢ U i)
      (fun i => isOpen_Ioo.prod (hU i))
      (fun i k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
        (aeT U hU (e k i)) z.2) hsource qO
  obtain ⟨τ, hτ, D, hD⟩ := fNU (fun k => e (σ k)) L
    (fun k => he (σ k)) (fun i j x y => by
      obtain ⟨C, hC⟩ := hb i j x y
      exact ⟨C, fun k => hC (σ k)⟩)
  let ρ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  have hconn : ∀ k (q : (S.carrier (ρ k)).carrier) r, IsPreconnected (ball q r) := by
    intro k q r
    rw [d5.dDV]
    exact ((S.flow (ρ k)).w9 0).isPreconnected_ball q r
  have iC9 : ∀ i, ax4 (U i)
      (fun k => ((S.flow (ρ k)).flow.metric 0).c7
        (aeT U hU (e (ρ k) i))) := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := iC7 i K hK hKU m
    exact ⟨C, hρ.tendsto_atTop.eventually hC⟩
  have fpE : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((S.flow (ρ k)).flow.metric 0).c7
          (aeT U hU (e (ρ k) i)) x v v := by
    intro i K hK hKU
    obtain ⟨a, ha, hbound⟩ := aBS i K hK hKU
    exact ⟨a, ha, hρ.tendsto_atTop.eventually hbound⟩
  have hbound := ePb U hU
    (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
    hconn (fun k => hsmooth (ρ k)) (fun k => (S.flow (ρ k)).flow.metric 0)
    iC9 fpE
  have asK : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e (ρ k) i₀ p) R ⊆ ⋃ i ∈ s, e (ρ k) i '' K i := by
    intro R hR
    obtain ⟨s, K, hK, hcover⟩ := hcover R hR
    exact ⟨s, K, hK, hρ.tendsto_atTop.eventually hcover⟩
  have erO : ∀ t ∈ Ioo T' T, ∀ i x, x ∈ U i → ∃ a : ℝ,
      0 < a ∧ ∀ᶠ k in atTop, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((S.flow (ρ k)).flow.metric t).c7
          (aeT U hU (e (ρ k) i)) x v v := by
    intro t ht i x hx
    obtain ⟨a, ha, hpos⟩ := mo t ht i x hx
    exact ⟨a, ha, hρ.tendsto_atTop.eventually hpos⟩
  obtain ⟨G, hcomplete⟩ := zm2
    (S.subsequence ρ) hT U hU (fun k => e (ρ k)) D hD L (fun k => he (ρ k))
    c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k)) (fun k => hsmooth (ρ k))
    hbound p (fun k => hbase (ρ k)) asK B aHj
    (fun i m K hK hKU u hu => hτ.tendsto_atTop.eventually (bfJ i m K hK hKU u hu))
    erO
  exact ⟨G.c2f hρ, hcomplete⟩
end PoincareMT.adN
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem dMZ (g : RiemannianMetric n M) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    (T x v) ^ 2 ≤ (g.acp T x) ^ 2 * ∏ i, g.inner x (v i) (v i) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  obtain ⟨A, hA⟩ := hT.1 x
  have caO : T x v = ∑ a : Fin k → Fin d,
      (∏ i, b.repr (v i) (a i)) * T x (fun i ↦ b (a i)) := by
    rw [hA v]
    calc
      A v = A (fun i ↦ ∑ j, b.repr (v i) j • b j) := by
        simp only [b.sum_repr]
      _ = ∑ a : Fin k → Fin d, A (fun i ↦ b.repr (v i) (a i) • b (a i)) :=
        A.map_sum _
      _ = _ := by simp only [A.map_smul_univ, smul_eq_mul, hA]
  have uVi (z : Qb (𝓡 n) x) :
      ∑ j, (b.repr z j) ^ 2 = g.inner x z z := by
    calc
      _ = ∑ j, ‖inner ℝ (b j) z‖ ^ 2 := by
        simp only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      _ = ‖z‖ ^ 2 := b.sum_sq_norm_inner_right z
      _ = _ := (real_inner_self_eq_norm_sq z).symm
  have hCoeff : (∑ a : Fin k → Fin d, (∏ i, b.repr (v i) (a i)) ^ 2) =
      ∏ i, g.inner x (v i) (v i) := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin d) ↦ (b.repr (v i) j) ^ 2)]
    exact Finset.prod_congr rfl (fun i _ ↦ uVi (v i))
  have b94 : (∑ a : Fin k → Fin d, (T x (fun i ↦ b (a i))) ^ 2) =
      (g.acp T x) ^ 2 := by
    symm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [caO]
  calc
    _ ≤ (∑ a : Fin k → Fin d, (∏ i, b.repr (v i) (a i)) ^ 2) *
        ∑ a : Fin k → Fin d, (T x (fun i ↦ b (a i))) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by rw [hCoeff, b94, mul_comm]
set_option backward.isDefEq.respectTransparency false in
theorem cz7 {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v : Qb (𝓡 n) x) :
    |D.e4 x v v| ≤ (n : ℝ) * D.iQ x * g.inner x v v := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have b94 : g.acp D.wX x = D.iQ x :=
    D.aXU x
  have hN : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have hV : 0 ≤ g.inner x v v := real_inner_self_nonneg (x := v)
  have d7w (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      |D.jW x v (b i) v (b i)| ≤ D.iQ x * g.inner x v v := by
    have h := dMZ g
      (isSmoothCovariantTensor_riemannEvaluation D) x ![v, b i, v, b i]
    have hb : g.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp only [aO.wX, b94, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hb, mul_one] at h
    have hNV := mul_nonneg hN hV
    have hAbs : |D.jW x v (b i) v (b i)| ^ 2 ≤
        (D.iQ x * g.inner x v v) ^ 2 := by
      rw [sq_abs]
      nlinarith only [h]
    nlinarith only [hAbs, abs_nonneg (D.jW x v (b i) v (b i)), hNV]
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  calc
    _ ≤ ∑ i, |D.jW x v (b i) v (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        D.iQ x * g.inner x v v := Finset.sum_le_sum fun i _ ↦ d7w i
    _ = _ := by simp [hdim, mul_assoc]
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fMX
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    (aNP : cRb D.flow W)
    (B : aGH)
    (T : ℝ) (hT : T ∈ D.flow.vO) where
  fMZ : (D.flow.slice T).carrier
  K : aO9 D
  C : aRf D K
  H : aUv D W
      (aNP.cAs T hT fMZ) K C
  A : baw D W
      (aNP.cAs T hT fMZ) K C H B
abbrev fMX.P
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {aNP : cRb D.flow W}
    {B : aGH}
    {T : ℝ} {hT : T ∈ D.flow.vO}
    (J : fMX D W aNP B T hT) :
    aMw D.flow T W :=
  aNP.cAs T hT J.fMZ
structure dBl
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    (aNP : cRb D.flow W) where
  esp : aPQ.{u}
  ff0 : aGH
  initial : bWU esp aNP.dBm
    (D.flow.metric 0)
  ag7 : b5R.{u} esp.quotient
  aoN : aLi.{u}
  ari : a1z ag7.toaVC aoN
  aPI : bR3.{u}
  bAs : daU ag7.toaVC aPI ari
  ljN : dBo D.flow Set.univ
  clO : esu D.flow Set.univ
  oL1 :
    ∀ (T : ℝ) (hT : T ∈ D.flow.vO),
      ∃ n : ℕ,
        ∃ packages : Fin n →
          fMX D W aNP ff0 T hT,
          ∀ x : (D.flow.slice T).carrier,
            ∃ i : Fin n,
              x ∈ Set.range
                ((packages i).P.component
                  ⟨T, ⟨D.flow.ao7 hT, le_rfl⟩⟩).inclusion
structure jzA
    {M : Type u} [Qc M] [Qr M] [Qt M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (N : aPs (M := M))
    (G : b5S N) where
  g₀ : k5
  D : ayb.{u} g₀
  gwT : D.flow = G.certificate.flow
  W : aFb D.flow
  aNP : cRb D.flow W
  icC : IsConnected (Set.univ : Set M)
  jzG : ∀ x : (D.flow.slice 0).carrier,
    jzH (FundamentalGroup (D.flow.slice 0).carrier x)
  continuation : dBl D W aNP
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def u3V : Prop :=
  ∀ {g₀ : k5}
    (D : ayb.{u} g₀)
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    (L : dQ1 P B X)
    (I : cRd X L)
    (HX : cAt X)
    (C69 : icp L I HX),
    ∀ (J : ljL D W P L I HX C69),
    Nonempty (u3W J)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem vH7 (T τ₁ τ₂ : ℝ) (x y : G.Point) :
    c0P (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y =
      (fun r => Real.sqrt Q * r) '' c0P G T τ₁ τ₂ x y := by
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    let q := doG j5 acC G Q hQ a p
    refine ⟨ag5 G q, ⟨q, rfl⟩, ?_⟩
    have h := fiF j5 acC G Q hQ a q
    rw [fQE] at h
    exact h.symm
  · rintro ⟨r, ⟨p, rfl⟩, rfl⟩
    exact ⟨bTs j5 acC G Q hQ a p,
      fiF j5 acC G Q hQ a p⟩
theorem vH8 {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (h : btD G T τ₁ τ₂ x y) :
    aMx (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y =
      Real.sqrt Q * aMx G T τ₁ τ₂ x y := by
  unfold aMx
  rw [vH7]
  exact ((OrderIso.mulLeft₀ (Real.sqrt Q) (Real.sqrt_pos.mpr hQ)).map_csInf' h.1 h.2).symm
theorem o1b {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (hτ₂ : 0 < τ₂) (h : btD G T τ₁ τ₂ x y) :
    aQx (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y =
      aQx G T τ₁ τ₂ x y := by
  unfold aQx
  rw [vH8 j5 acC G Q hQ a h, Real.sqrt_mul hQ.le]
  field_simp [(Real.sqrt_pos.mpr hQ).ne', (Real.sqrt_pos.mpr hτ₂).ne']
noncomputable def d9i (G : wN n X time I)
    (T τ : ℝ) (x q : G.Point) : ℝ :=
  Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-aQx G T 0 τ x q)
theorem o1c {T τ : ℝ} {x q : G.Point}
    (hτ : 0 < τ) (h : btD G T 0 τ x q) :
    d9i (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x q =
      Real.rpow Q (-(n : ℝ) / 2) * d9i G T τ x q := by
  have hl := o1b j5 acC G Q hQ a hτ h
  rw [mul_zero] at hl
  unfold d9i
  rw [hl]
  change (Q * τ) ^ (-(n : ℝ) / 2) * Real.exp
      (-aQx G T 0 τ x q) = _
  rw [Real.mul_rpow hQ.le hτ.le]
  simp only [div_eq_mul_inv, neg_mul]
  ac_rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem o1n
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) :
    (∀ q : zH (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * τ₁) (Q * τ₂) x y,
      ajV q → EqOn q.curve (bTs j5 acC G Q hQ a p).curve
        (Icc (Q * τ₁) (Q * τ₂))) ↔
      ∀ q : zH G T τ₁ τ₂ x y,
        ajV q → EqOn q.curve p.curve (Icc τ₁ τ₂) := by
  constructor
  · intro h q hq s hs
    have hm := (ijF j5 acC G Q hQ a q).mpr hq
    have heq := h (bTs j5 acC G Q hQ a q) hm
      ⟨mul_le_mul_of_nonneg_left hs.1 hQ.le, mul_le_mul_of_nonneg_left hs.2 hQ.le⟩
    simpa only [o1a] using heq
  · intro h q hq s hs
    let q' := doG j5 acC G Q hQ a q
    have hq' : ajV q' := by
      apply (ijF j5 acC G Q hQ a q').mp
      simpa only [q', fQE] using hq
    have ht : s / Q ∈ Icc τ₁ τ₂ :=
      ⟨(le_div_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.1),
        (div_le_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.2)⟩
    have heq := h q' hq' ht
    change q.curve (Q * (s / Q)) = p.curve (s / Q) at heq
    rw [mul_div_cancel₀ _ hQ.ne'] at heq
    exact heq
end PoincareMT.k6
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
theorem wrU
    {F : ℝ → ℝ} {a c : ℝ} (hF : Qu F a 0)
    (afR : ∀ t ∈ Icc (0 : ℝ) 1,
      F t = (1 - t) * F 0 + t * F 1 - t * (1 - t) * c / 2) :
    F 1 = F 0 + a + c / 2 := by
  have hp : Qu
      (fun t : ℝ => (1 - t) * F 0 + t * F 1 - t * (1 - t) * c / 2)
      (-F 0 + F 1 - c / 2) 0 := by
    convert! ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (F 0)).add
      ((hasDerivAt_id 0).mul_const (F 1)) |>.sub
      (((hasDerivAt_id 0).mul
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0))).mul_const c |>.div_const 2))
      using 1
    simp
  have hw := hp.hasDerivWithinAt.congr afR (by norm_num)
  have heq := (uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv
    (Icc (0 : ℝ) 1) hF.hasDerivWithinAt hw
  linarith
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter PoincareMT Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.air.alU
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local instance : Qd
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
theorem wvR
    (g : RiemannianMetric n M)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {a : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (ha : Qo (𝓡 n) (𝓡 n) ∞ a x) (hx : a x ∈ Φ.target)
    (u v : Qa ℝ (Fin n)) :
    g.c7 Φ (Φ.symm (a x))
        (fderiv ℝ (Φ.symm ∘ a) x u) (fderiv ℝ (Φ.symm ∘ a) x v) =
      g.c7 a x u v := by
  let f : Qa ℝ (Fin n) → Qa ℝ (Fin n) := Φ.symm ∘ a
  have hf : Qo (𝓡 n) (𝓡 n) ∞ f x :=
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hx)).comp x ha
  have hΦ : Qo (𝓡 n) (𝓡 n) ∞ Φ (f x) :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hx))
  have heq : Φ ∘ f =ᶠ[𝓝 x] a := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hx)]
      with y hy
    exact Φ.right_inv hy
  calc
    _ = g.c7 (Φ ∘ f) x u v := by
      change g.inner (Φ (f x))
        (mfderiv (𝓡 n) (𝓡 n) Φ (f x) (fderiv ℝ f x u))
        (mfderiv (𝓡 n) (𝓡 n) Φ (f x) (fderiv ℝ f x v)) = _
      unfold RiemannianMetric.c7
      rw [mfderiv_comp x (hΦ.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    _ = _ := by
      change g.inner ((Φ ∘ f) x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ f) x u)
        (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ f) x v) = _
      rw [heq.mfderiv_eq, heq.self_of_nhds]
      rfl
theorem wvq
    (g : ℕ → RiemannianMetric n M) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {r s R : ℝ} (hrs : r < s) (hsR : s < R)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 R)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) R)
    (ads : ∀ k x, x ∈ Metric.ball 0 R →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {U : ℕ → Set (Qa ℝ (Fin n))} (hU : ∀ i, IsOpen (U i))
    (a : ℕ → ℕ → Qa ℝ (Fin n) → M)
    (ha : ∀ i, ∀ᶠ k in atTop,
      Qq (𝓡 n) (𝓡 n) ∞ (a i k) (U i) ∧
      ∀ x ∈ U i, a i k x ∈ (g k).ball (q k) r)
    (A : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hA : ∀ i, Qj ℝ ∞ (A i) (U i))
    (agt : ∀ i x, x ∈ U i → ∀ v, v ≠ 0 → 0 < A i x v v)
    (a0q : ∀ i m K, Qm K → K ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (a i k)))
        (iteratedFDeriv ℝ m (A i)) atTop K)
    (a7x : ∀ m K, Qm K → K ⊆ Metric.ball (0 : Qa ℝ (Fin n)) s →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((g k).c7 (Φ k)))
        (iteratedFDeriv ℝ m (fun _ : Qa ℝ (Fin n) => innerSL ℝ)) atTop K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ f : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n),
        (∀ i, Qj ℝ ∞ (f i) (U i)) ∧
        (∀ i, MapsTo (f i) (U i) (Metric.closedBall 0 r)) ∧
        (∀ i m K, Qm K → K ⊆ U i → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m ((Φ (σ k)).symm ∘ a i (σ k)))
          (iteratedFDeriv ℝ m (f i)) atTop K) ∧
        (∀ i x, x ∈ U i → ∀ u v,
          inner ℝ (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v) = A i x u v) ∧
        (∀ i x, x ∈ U i → Function.Injective (fderiv ℝ (f i) x)) ∧
        ∀ i j x y, x ∈ U i → y ∈ U j →
          (∀ᶠ k in atTop, a i k x = a j k y) → f i x = f j y := by
  let fseq (i k : ℕ) := (Φ k).symm ∘ a i k
  have lU (k : ℕ) {z : M} (hz : z ∈ (g k).ball (q k) r) :
      z ∈ (Φ k).target := by
    rw [htarget k]
    exact hz.trans_le (ENNReal.ofReal_le_ofReal (hrs.trans hsR).le)
  have cQ (k : ℕ) {z : M} (hz : z ∈ (g k).ball (q k) r) :
      (Φ k).symm z ∈ Metric.ball 0 r := by
    have he := ads k ((Φ k).symm z) (hsource k ▸ (Φ k).map_target (lU k hz))
    have hright : Φ k ((Φ k).symm z) = z := (Φ k).right_inv (lU k hz)
    rw [hright] at he
    change (g k).edist (q k) z < ENNReal.ofReal r at hz
    rw [he, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have cQa (i : ℕ) : a2s (U i)
      (fun k => (g k).c7 (a i k)) := by
    intro K _ hKU
    filter_upwards [ha i] with k hk
    refine ⟨U i, hU i, hKU, fun x hx => ?_⟩
    exact ((g k).aii
      (hk.1.contMDiffAt ((hU i).mem_nhds hx))).contDiffWithinAt
  have aHj : a2s
      (Metric.ball (0 : Qa ℝ (Fin n)) s)
      (fun k => (g k).c7 (Φ k)) := by
    intro K _ hKU
    refine Eventually.of_forall fun k => ⟨Metric.ball 0 s, Metric.isOpen_ball, hKU, ?_⟩
    intro x hx
    have hxΦ : x ∈ (Φ k).source :=
      (hsource k).symm ▸ Metric.ball_subset_ball hsR.le hx
    exact ((g k).aii
      ((Φ k).contMDiffOn.contMDiffAt ((Φ k).open_source.mem_nhds hxΦ))).contDiffWithinAt
  have buX (i : ℕ) : a2s (U i) (fseq i) := by
    intro K _ hKU
    filter_upwards [ha i] with k hk
    refine ⟨U i, hU i, hKU, fun x hx => ?_⟩
    exact (contMDiffAt_iff_contDiffAt.mp
      (((Φ k).symm.contMDiffOn.contMDiffAt
        ((Φ k).open_target.mem_nhds (lU k (hk.2 x hx)))).comp x
        (hk.1.contMDiffAt ((hU i).mem_nhds hx)))).contDiffWithinAt
  have hcompact (i : ℕ) (K : Set (Qa ℝ (Fin n))) (_ : Qm K)
      (hKU : K ⊆ U i) : ∃ L, Qm L ∧ L ⊆ Metric.ball 0 s ∧
      ∀ᶠ k in atTop, MapsTo (fseq i k) K L := by
    refine ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r,
      Metric.closedBall_subset_ball hrs, ?_⟩
    filter_upwards [ha i] with k hk x hx
    exact Metric.ball_subset_closedBall (cQ k (hk.2 x (hKU hx)))
  have d7 (i : ℕ) (K : Set (Qa ℝ (Fin n))) (_ : Qm K)
      (hKU : K ⊆ U i) : ∀ᶠ k in atTop, ∀ x ∈ K, ∀ u v,
      (g k).c7 (Φ k) (fseq i k x)
        (fderiv ℝ (fseq i k) x u) (fderiv ℝ (fseq i k) x v) =
      (g k).c7 (a i k) x u v := by
    filter_upwards [ha i] with k hk x hx u v
    exact wvR (g k) (Φ k)
      (hk.1.contMDiffAt ((hU i).mem_nhds (hKU hx)))
      (lU k (hk.2 x (hKU hx))) u v
  obtain ⟨σ, hσ, f, hf, _, hlim, cr9⟩ :=
    aF4.sXw
      hU (fun _ => Metric.isOpen_ball) cQa (fun _ => aHj) buX
      hA (fun _ => contDiffOn_const)
      (fun _ k _ _ _ _ => (g k).symm _ _ _)
      (fun _ k _ _ _ _ => (g k).symm _ _ _)
      agt (fun _ _ _ v hv => real_inner_self_pos.mpr hv) a0q
      (fun _ => a7x) hcompact d7
  have hpoint (i : ℕ) {x : Qa ℝ (Fin n)} (hx : x ∈ U i) :
      Tendsto (fun k => fseq i (σ k) x) atTop (𝓝 (f i x)) :=
    (aF4.ckD (hU i) (hlim i 0)).tendsto_at hx
  refine ⟨σ, hσ, f, hf, ?_, hlim, cr9, ?_, ?_⟩
  · intro i x hx
    apply Metric.isClosed_closedBall.mem_of_tendsto (hpoint i hx)
    filter_upwards [hσ.tendsto_atTop.eventually (ha i)] with k hk
    exact Metric.ball_subset_closedBall (cQ (σ k) (hk.2 x hx))
  · intro i x hx
    apply (injective_iff_map_eq_zero (fderiv ℝ (f i) x)).mpr
    intro v hv
    by_contra hne
    have he := cr9 i x hx v v
    rw [hv] at he
    have he' : A i x v v = 0 := by simpa only [map_zero, zero_apply] using he.symm
    exact (agt i x hx v hne).ne' he'
  · intro i j x y hx hy heq
    apply tendsto_nhds_unique (hpoint i hx)
    apply (hpoint j hy).congr'
    filter_upwards [hσ.tendsto_atTop.eventually heq] with k hk
    change (Φ (σ k)).symm (a j (σ k) y) = (Φ (σ k)).symm (a i (σ k) x)
    rw [hk]
theorem wvr
    {X : Type*} [Qc X]
    [Qe (Qa ℝ (Fin n)) X] [Qf (𝓡 n) ∞ X]
    (h : RiemannianMetric n X)
    (e : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) X ∞)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).target)
    (f : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hf : ∀ i, Qj ℝ ∞ (f i) (e i).source)
    (lV : ∀ i j x y, x ∈ (e i).source → y ∈ (e j).source →
      e i x = e j y → f i x = f j y)
    (d7 : ∀ i x, x ∈ (e i).source → ∀ u v,
      inner ℝ (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v) =
        h.c7 (e i) x u v) :
    ∃ F : X → Qa ℝ (Fin n),
      Qi (𝓡 n) (𝓡 n) ∞ F ∧
      (∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) F x)) ∧
      (∀ x, ∀ u v : Qb (𝓡 n) x,
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x u) (mfderiv (𝓡 n) (𝓡 n) F x v) =
          h.inner x u v) ∧
      ∀ i x, x ∈ (e i).source → F (e i x) = f i x := by
  classical
  choose index hindex using hcover
  let F : X → Qa ℝ (Fin n) := fun x => f (index x) ((e (index x)).symm x)
  have lC (i : ℕ) (x : Qa ℝ (Fin n)) (hx : x ∈ (e i).source) :
      F (e i x) = f i x := by
    apply (lV i (index (e i x)) x ((e (index (e i x))).symm (e i x)) hx
      ((e (index (e i x))).map_target (hindex (e i x))) ?_).symm
    exact ((e (index (e i x))).right_inv (hindex (e i x))).symm
  have hlocal (i : ℕ) (x : X) (hx : x ∈ (e i).target) :
      F =ᶠ[𝓝 x] f i ∘ (e i).symm := by
    filter_upwards [(e i).open_target.mem_nhds hx] with y hy
    have hh := lC i ((e i).symm y) ((e i).map_target hy)
    have hright : e i ((e i).symm y) = y := (e i).right_inv hy
    simpa only [hright, Function.comp_apply] using hh
  have hF : Qi (𝓡 n) (𝓡 n) ∞ F := by
    intro x
    let i := index x
    have hi := hindex x
    have hfi : Qo (𝓡 n) (𝓡 n) ∞ (f i) ((e i).symm x) :=
      ((hf i).contDiffAt ((e i).open_source.mem_nhds ((e i).map_target hi))).contMDiffAt
    exact (hfi.comp x ((e i).symm.contMDiffOn.contMDiffAt
      ((e i).open_target.mem_nhds hi))).congr_of_eventuallyEq (hlocal i x hi)
  have aMg (i : ℕ) (z : Qa ℝ (Fin n)) (hz : z ∈ (e i).source) :
      ∀ u v : Qb (𝓡 n) (e i z),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) F (e i z) u)
          (mfderiv (𝓡 n) (𝓡 n) F (e i z) v) = h.inner (e i z) u v := by
    have heq : F ∘ e i =ᶠ[𝓝 z] f i := by
      filter_upwards [(e i).open_source.mem_nhds hz] with w hw
      exact lC i w hw
    have hderiv : (mfderiv (𝓡 n) (𝓡 n) F (e i z)).comp
        (mfderiv (𝓡 n) (𝓡 n) (e i) z) = fderiv ℝ (f i) z := by
      rw [← mfderiv_comp z ((hF (e i z)).mdifferentiableAt (by simp))
        (((e i).contMDiffOn.contMDiffAt ((e i).open_source.mem_nhds hz)).mdifferentiableAt
          (by simp)), heq.mfderiv_eq, mfderiv_eq_fderiv]
    have hsurj := ((e i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hz).mfderivToContinuousLinearEquiv
      (by simp) |>.surjective
    intro u v
    obtain ⟨u', rfl⟩ := hsurj u
    obtain ⟨v', rfl⟩ := hsurj v
    have hu := congrArg (fun L => L u') hderiv
    have hv := congrArg (fun L => L v') hderiv
    simp only [ContinuousLinearMap.comp_apply] at hu hv
    change inner ℝ
      (mfderiv (𝓡 n) (𝓡 n) F (e i z) (mfderiv (𝓡 n) (𝓡 n) (e i) z u'))
      (mfderiv (𝓡 n) (𝓡 n) F (e i z) (mfderiv (𝓡 n) (𝓡 n) (e i) z v')) = _
    rw [hu, hv]
    exact d7 i z hz u' v'
  have ahv (x : X) : ∀ u v : Qb (𝓡 n) x,
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x u) (mfderiv (𝓡 n) (𝓡 n) F x v) =
        h.inner x u v := by
    let i := index x
    have hi := hindex x
    have hright : e i ((e i).symm x) = x := (e i).right_inv hi
    rw [← hright]
    exact aMg i ((e i).symm x) ((e i).map_target hi)
  refine ⟨F, hF, ?_, ahv, lC⟩
  intro x
  apply (injective_iff_map_eq_zero (mfderiv (𝓡 n) (𝓡 n) F x)).mpr
  intro v hv
  by_contra hne
  have he := ahv x v v
  rw [hv] at he
  change (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] ℝ) 0 0 = _ at he
  simp only [map_zero] at he
  exact (h.pos x v hne).ne' he.symm
theorem wvN
    (g : ℕ → RiemannianMetric n M)
    (Φ : ℕ → Qa ℝ (Fin n) → M)
    {r : ℝ} (hΦ : ∀ k, Qq (𝓡 n) (𝓡 n) ∞ (Φ k) (Metric.ball 0 r))
    (hcoeff : TendstoUniformlyOn (fun k => (g k).c7 (Φ k))
      (fun _ : Qa ℝ (Fin n) => innerSL ℝ) atTop (Metric.closedBall 0 r))
    {a75 lIS : ℕ → Qa ℝ (Fin n)}
    {x y : Qa ℝ (Fin n)}
    (hx : Tendsto a75 atTop (𝓝 x)) (hy : Tendsto lIS atTop (𝓝 y))
    (lU : ∀ᶠ k in atTop, a75 k ∈ Metric.ball 0 r ∧ lIS k ∈ Metric.ball 0 r)
    {pk5 : ℕ → ℝ} {d : ℝ} (hd : Tendsto pk5 atTop (𝓝 d))
    (jG : ∀ᶠ k in atTop,
      pk5 k ≤ ((g k).edist (Φ k (a75 k)) (Φ k (lIS k))).toReal) :
    d ≤ dist x y := by
  let : Qd
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let B₀ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have aZA (v w : Qa ℝ (Fin n)) : B₀ v w = inner ℝ v w := rfl
  have hbound (ε : ℝ) (hε : 0 < ε) : d ≤ Real.sqrt (1 + ε) * dist x y := by
    have j4 : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : Qa ℝ (Fin n)) r,
        ∀ v, (g k).c7 (Φ k) z v v ≤ (1 + ε) * ‖v‖ ^ 2 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcoeff ε hε] with k hk z hz v
      have hnorm : ‖(g k).c7 (Φ k) z - B₀‖ ≤ ε := by
        simpa only [B₀, dist_eq_norm, norm_sub_rev] using
          (hk z (Metric.ball_subset_closedBall hz)).le
      have zL : |(g k).c7 (Φ k) z v v - inner ℝ v v| ≤
          ε * ‖v‖ ^ 2 := by
        calc
          _ ≤ ‖(g k).c7 (Φ k) z - B₀‖ * ‖v‖ * ‖v‖ := by
            simpa only [sub_apply, aZA, Real.norm_eq_abs] using
              ((g k).c7 (Φ k) z - B₀).le_opNorm₂ v v
          _ ≤ ε * ‖v‖ ^ 2 := by
            simpa only [pow_two, mul_assoc] using
              mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg v) (norm_nonneg v))
      have hsq : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      linarith [(abs_le.mp zL).2]
    apply le_of_tendsto_of_tendsto hd (tendsto_const_nhds.mul (hx.dist hy))
    filter_upwards [lU, jG, j4] with k aOh gmz wvT
    exact gmz.trans ((g k).toReal_edist_le_of_pullback_upper Metric.isOpen_ball
      (convex_ball 0 r) (hΦ k) (by positivity) wvT aOh.1 aOh.2)
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt (1 + ε) * dist x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (dist x y)) := by
    have hcont : ContinuousAt (fun ε : ℝ => Real.sqrt (1 + ε) * dist x y) 0 := by
      fun_prop
    simpa only [nhdsWithin, add_zero, Real.sqrt_one, one_mul] using
      hcont.tendsto.mono_left (show 𝓝 (0 : ℝ) ⊓ 𝓟 (Ioi 0) ≤ 𝓝 0 from inf_le_left)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem lIW
    {ι : Type*} {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)] (i : ι) (f : Qa ℝ (Fin n) → M)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U i) :
    g.c7 (adN.aeT U hU
      (fun y : Piece U i => f y)) x = g.c7 f x := by
  have heq : adN.aeT U hU (fun y : Piece U i => f y)
      =ᶠ[𝓝 x] f := by
    filter_upwards [(hU i).mem_nhds hx] with y hy
    exact adN.a6H U hU
      (fun z : Piece U i => f z) ⟨y, hy⟩
  ext v w
  change g.inner _ (mfderiv (𝓡 n) (𝓡 n) _ x v) (mfderiv (𝓡 n) (𝓡 n) _ x w) =
    g.inner _ (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
  rw [heq.mfderiv_eq, heq.self_of_nhds]
theorem jMG
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
    (hsource : U ⊆ Φ.source) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun x : U => Φ x) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  exact (Poincare.bHw (𝓡 n) U hU ∞ x).comp (𝓡 n) M
    (Φ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (hsource x.property))
theorem pk8
    {n : ℕ} {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, T3Space (M k)]
    [∀ k, PreconnectedSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)] [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (q : ∀ k, ℕ → M k)
    (Φ : ∀ k, ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (M k) ∞)
    (h : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {S r : ℝ} (hr : 0 < r) (hrS : 3 * r ≤ S)
    (hsource : ∀ k j, (Φ k j).source = Metric.ball 0 S)
    (htarget : ∀ k j, (Φ k j).target = (g k).ball (q k j) S)
    (ads : ∀ k j x, x ∈ Metric.ball 0 S →
      (g k).edist (q k j) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (aBS : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (g k).c7 (Φ k j) x v v ∧
      (g k).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (qO : ∀ j m C, IsCompact C → C ⊆ Metric.ball 0 r → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (Φ k j)))
      (iteratedFDeriv ℝ m (h j).jd) atTop C) :
    let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
    letI : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    ∀ (d : ∀ i j, C(Piece U i × Piece U j, ℝ)),
      (∀ i j (x : Piece U i) (y : Piece U j), Tendsto
        (fun k => ((g k).edist (Φ k i x) (Φ k j y)).toReal)
        atTop (𝓝 (d i j (x, y)))) →
      ∀ i j, ax4
        (Subtype.val '' adN.overlap (fun i j => d i j) i j)
        (fun k => adN.azr U hU
          (fun x : Piece U i => Function.invFun (fun y : Piece U j => Φ k j y) (Φ k i x))) := by
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  dsimp only
  intro d hd i j
  let : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
  let e : ∀ k j, Piece U j → M k := fun k j x => Φ k j x
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by linarith)
  have hs (k j : ℕ) : U j ⊆ (Φ k j).source := by
    rw [hsource]
    exact hsub
  have hdist (k j : ℕ) (x y : Piece U j) :
      (1 / 2 : ℝ) * dist x y ≤ dist (e k j x) (e k j y) ∧
        dist (e k j x) (e k j y) ≤ (3 / 2 : ℝ) * dist x y := by
    have hh := (g k).toReal_edist_bounds_of_normal_pullback_bounds (q k j) (Φ k j)
      hr hrS (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (hsource k j) (htarget k j) (ads k j) (aBS k j) x.property y.property
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Real.sqrt_div, h4, h9] at hh
    exact hh
  have zO (k j : ℕ) : LipschitzWith (3 / 2 : ℝ≥0) (e k j) :=
    LipschitzWith.of_dist_le_mul (fun x y => by simpa using (hdist k j x y).2)
  have hopen (k j : ℕ) : Topology.IsOpenEmbedding (e k j) :=
    (Φ k j).toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion (hs k j)
        ((hU j).preimage continuous_subtype_val))
  have hconn (k : ℕ) (p : M k) (s : ℝ) : IsPreconnected (Metric.ball p s) := by
    rw [(g k).toMetricSpace_ball]
    exact (g k).isPreconnected_ball p s
  have hsmooth : letI : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U j) :=
        fun j => letI : Nonempty (U j) := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
          (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k j, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k j) := by
    intro k j
    let : Nonempty (U j) := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    exact jMG (Φ k j) (U j) (hU j) (hs k j)
  have hcoeff (k j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ U j) :
      (g k).c7 (adN.aeT U hU (e k j)) x =
        (g k).c7 (Φ k j) x :=
    (g k).lIW U hU j (Φ k j) hx
  have lH3 (j : ℕ) : ax4 (U j)
      (fun k => (g k).c7 (adN.aeT U hU (e k j))) := by
    have hb := eaI (hU j)
      (show ContDiffOn ℝ ∞ (h j).jd (U j) from
        fun x _ => ((h j).afL x).contDiffWithinAt) (qO j)
    intro C hC hCU m
    obtain ⟨B, hB⟩ := hb C hC hCU m
    refine ⟨B, hB.mono ?_⟩
    intro k hk x hx
    have heq : (g k).c7 (adN.aeT U hU (e k j))
        =ᶠ[𝓝 x] (g k).c7 (Φ k j) :=
      Filter.eventuallyEq_of_mem ((hU j).mem_nhds (hCU hx)) (hcoeff k j)
    rw [(heq.iteratedFDeriv ℝ m).self_of_nhds]
    exact hk x hx
  have nW (j : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (_ : IsCompact C) (hCU : C ⊆ U j) :
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ C, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g k).c7
          (adN.aeT U hU (e k j)) x v v := by
    refine ⟨1 / 4, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro k x hx v
    rw [hcoeff k j x (hCU hx)]
    exact (aBS k j x (Metric.ball_subset_ball (by linarith : r ≤ 3 * r) (hCU hx)) v).1
  exact adN.ePb U hU hd
    (fun _ => 3 / 2) zO (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun k j x y => (hdist k j x y).1) hopen hconn hsmooth g lH3 nW i j
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vTw
    {J J' : Set ℝ} (F : bY n M J) (F' : bY n M J')
    (oC : F.metric 0 = F'.metric 0)
    {t : ℝ} (ht : t ∈ interior J) (ht' : t ∈ interior J')
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x)
    (hX : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let c := extChartAt (𝓡 n) x
    let R := fun y (a b : TangentSpace (𝓡 n) y) =>
      (F.connection t).e4 y a b - (F'.connection t).e4 y a b
    let cR := fun (B C D : (y : M) → TangentSpace (𝓡 n) y) =>
      fderiv ℝ (fun z => R (c.symm z) (C (c.symm z)) (D (c.symm z)))
          (c x) (B x) -
        R x ((F.connection t).connection C x (B x)) (D x) -
        R x (C x) ((F.connection t).connection D x (B x))
    let A := fun s => CovariantDerivative.difference
      (F.connection s).connection (F'.connection s).connection x (Y x) (X x)
    let V' := fun s => (F'.connection s).connection Y x (X x)
    HasDerivAt A (deriv A t) t ∧
      (F.metric t).inner x (deriv A t) (Z x) =
        -cR X Y Z - cR Y Z X + cR Z X Y +
          2 * (F'.connection t).e4 x (A t) (Z x) -
          ((F.metric t).inner x (deriv V' t) (Z x) -
            (F'.metric t).inner x (deriv V' t) (Z x)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let c := extChartAt (𝓡 n) x
  let r := fun y (a b : TangentSpace (𝓡 n) y) => (F.connection t).e4 y a b
  let r' := fun y (a b : TangentSpace (𝓡 n) y) => (F'.connection t).e4 y a b
  let R := fun y (a b : TangentSpace (𝓡 n) y) => r y a b - r' y a b
  let D := fun (B C : (y : M) → TangentSpace (𝓡 n) y) =>
    (F.connection t).connection C x (B x)
  let D' := fun (B C : (y : M) → TangentSpace (𝓡 n) y) =>
    (F'.connection t).connection C x (B x)
  let euH := fun (B C : (y : M) → TangentSpace (𝓡 n) y) => D B C - D' B C
  let C := fun (B C W : (y : M) → TangentSpace (𝓡 n) y) =>
    fderiv ℝ (fun z => r (c.symm z) (C (c.symm z)) (W (c.symm z))) (c x) (B x) -
      r x (D B C) (W x) - r x (C x) (D B W)
  let C' := fun (B C W : (y : M) → TangentSpace (𝓡 n) y) =>
    fderiv ℝ (fun z => r' (c.symm z) (C (c.symm z)) (W (c.symm z))) (c x) (B x) -
      r' x (D' B C) (W x) - r' x (C x) (D' B W)
  let cR := fun (B C W : (y : M) → TangentSpace (𝓡 n) y) =>
    fderiv ℝ (fun z => R (c.symm z) (C (c.symm z)) (W (c.symm z))) (c x) (B x) -
      R x (D B C) (W x) - R x (C x) (D B W)
  let A := fun s => CovariantDerivative.difference
    (F.connection s).connection (F'.connection s).connection x (Y x) (X x)
  let V := fun s => (F.connection s).connection Y x (X x)
  let V' := fun s => (F'.connection s).connection Y x (X x)
  change HasDerivAt A (deriv A t) t ∧
    (F.metric t).inner x (deriv A t) (Z x) =
      -cR X Y Z - cR Y Z X + cR Z X Y + 2 * r' x (A t) (Z x) -
        ((F.metric t).inner x (deriv V' t) (Z x) -
          (F'.metric t).inner x (deriv V' t) (Z x))
  have hXx := (hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYx := (hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZx := (hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have aH8 (s : ℝ) : A s = V s - V' s := by
    have hh := IsCovariantDerivativeOn.difference_apply
      (F.connection s).connection.isCovariantDerivativeOnUniv
      (F'.connection s).connection.isCovariantDerivativeOnUniv (mem_univ x) hYx
    have hh' := congrArg
      (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L (X x)) hh
    dsimp only [A, V, V']
    exact hh'
  have hv : HasDerivAt V (deriv V t) t ∧
      (F.metric t).inner x (deriv V t) (Z x) = -C X Y Z - C Y Z X + C Z X Y :=
    fiQ F ht hU X Y Z hX hY hZ hx
  have hv' : HasDerivAt V' (deriv V' t) t ∧
      (F'.metric t).inner x (deriv V' t) (Z x) = -C' X Y Z - C' Y Z X + C' Z X Y := by
    simpa only [← oC] using
      (fiQ F' ht' hU X Y Z hX hY hZ hx)
  have hAd := (hv.1.sub hv'.1).congr_of_eventuallyEq (Filter.Eventually.of_forall aH8)
  have vTx : deriv A t = deriv V t - deriv V' t := hAd.deriv
  refine ⟨hAd.differentiableAt.hasDerivAt, ?_⟩
  have hcx : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have euI : c x ∈ c.target := mem_extChartAt_target x
  have vTy : c.symm (c x) ∈ U := by simpa only [hcx] using hx
  have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' euI)
  have oD {K : Set ℝ} (H : bY n M K) (htK : t ∈ interior K)
      (B W : (y : M) → TangentSpace (𝓡 n) y)
      (hB : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% B) U)
      (hW : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% W) U) :
      DifferentiableAt ℝ (fun z => (H.connection t).e4 (c.symm z)
        (B (c.symm z)) (W (c.symm z))) (c x) := by
    have hn : interior K ×ˢ (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 (t, c x) :=
      prod_mem_nhds (isOpen_interior.mem_nhds htK)
        (Filter.inter_mem (extChartAt_target_mem_nhds' euI)
          (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds vTy)))
    have hh := (lzM H hU B W hB hW x).contDiffAt hn
    have hs := hh.comp (c x) (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.differentiableAt (by simp)
  have hds (B W : (y : M) → TangentSpace (𝓡 n) y)
      (hB : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% B) U)
      (hW : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% W) U)
      (a : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun z => R (c.symm z) (B (c.symm z)) (W (c.symm z))) (c x) a =
      fderiv ℝ (fun z => r (c.symm z) (B (c.symm z)) (W (c.symm z))) (c x) a -
          fderiv ℝ (fun z => r' (c.symm z) (B (c.symm z)) (W (c.symm z))) (c x) a := by
    have hh := fderiv_sub (oD F ht B W hB hW) (oD F' ht' B W hB hW)
    change fderiv ℝ
        ((fun z => r (c.symm z) (B (c.symm z)) (W (c.symm z))) -
          (fun z => r' (c.symm z) (B (c.symm z)) (W (c.symm z)))) (c x) a = _
    simpa only [sub_apply] using congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L a) hh
  have he (a b : TangentSpace (𝓡 n) x) :
      HasDerivAt (fun s => (F'.metric s).inner x a b) (-2 * r' x a b) t :=
    (F'.equation t (interior_subset ht') x a b).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht')
  have hsub₁ (a b z : TangentSpace (𝓡 n) x) :
      r' x (a - b) z = r' x a z - r' x b z := by
    have hd : HasDerivAt (fun s => (F'.metric s).inner x (a - b) z)
        (-2 * r' x a z - (-2 * r' x b z)) t := by
      refine ((he a z).sub (he b z)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall (fun s => by
        simp only [Pi.sub_apply, map_sub, sub_apply])
    have hh := (he (a - b) z).unique hd
    linarith only [hh]
  have cmA (a b z : TangentSpace (𝓡 n) x) :
      r' x a (b - z) = r' x a b - r' x a z := by
    have hd : HasDerivAt (fun s => (F'.metric s).inner x a (b - z))
        (-2 * r' x a b - (-2 * r' x a z)) t := by
      refine ((he a b).sub (he a z)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall (fun s => by
        simp only [Pi.sub_apply, map_sub, sub_apply])
    have hh := (he a (b - z)).unique hd
    linarith only [hh]
  have hsymm (a b : TangentSpace (𝓡 n) x) : r' x a b = r' x b a := by
    have hb := (he b a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => (F'.metric s).symm x a b))
    have hh := (he a b).unique hb
    linarith only [hh]
  have hCs (B W Q : (y : M) → TangentSpace (𝓡 n) y)
      (hW : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% W) U)
      (hQ : ContMDiffOn (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Q) U) :
      C B W Q - C' B W Q =
        cR B W Q - r' x (euH B W) (Q x) - r' x (W x) (euH B Q) := by
    dsimp only [C, C', cR]
    rw [hds W Q hW hQ (B x)]
    dsimp only [R, euH]
    rw [hsub₁, cmA]
    ring
  have a8J (B W : (y : M) → TangentSpace (𝓡 n) y)
      (hB : MDifferentiableAt (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% B) x)
      (hW : MDifferentiableAt (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% W) x) :
      euH B W = euH W B := by
    have hh : D B W - D W B = VectorField.mlieBracket (𝓡 n) B W x :=
      ((F.connection t).connection.torsion_eq_zero_iff.mp
        (F.connection t).aTg) hB hW
    have hh' : D' B W - D' W B = VectorField.mlieBracket (𝓡 n) B W x :=
      ((F'.connection t).connection.torsion_eq_zero_iff.mp
        (F'.connection t).aTg) hB hW
    rw [sub_eq_iff_eq_add] at hh hh'
    dsimp only [euH]
    rw [hh, hh']
    module
  have h1 := hCs X Y Z hY hZ
  have h2 := hCs Y Z X hZ hX
  have h3 := hCs Z X Y hX hY
  rw [a8J Y X hYx hXx, hsymm (Z x) (euH X Y),
    hsymm (euH Y Z) (X x)] at h2
  rw [a8J Z X hZx hXx, a8J Z Y hZx hYx,
    hsymm (euH X Z) (Y x)] at h3
  have hAt : A t = euH X Y := aH8 t
  rw [vTx, map_sub, sub_apply, hAt]
  linarith only [hv.2, hv'.2, h1, h2, h3]
section vTz
open scoped BigOperators
open Bundle Manifold Filter
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vTA
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C a : ℝ} (hT : 0 < T) (F : bY n M (Ico 0 T))
    (hRm : ∀ s ∈ Ico 0 T, ∀ x : M,
      (F.connection s).iQ x ≤ C)
    (ha : 0 < a) (haT : a < T) (x0 : M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (aHh : K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x0).target) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let Gamma := fun (s : ℝ) (i j l : Fin n) (z : V) =>
      theta l (c.symm z)
        ((F.connection s).connection (E j) (c.symm z) (E i (c.symm z)))
    ∀ m : ℕ, ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
        ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ B) ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
        DifferentiableAt ℝ
            (fun r => iteratedFDeriv ℝ q (Gamma r i j l) z) s ∧
          ‖deriv (fun r => iteratedFDeriv ℝ q (Gamma r i j l) z) s‖ ≤ R) ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ t ∈ Ico a T,
        ∀ z ∈ K, ∀ i j l : Fin n,
          ‖iteratedFDeriv ℝ q (Gamma t i j l) z -
              iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ R * |t - s|) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let N := fun (s : ℝ) (i j : Fin n) (x : M) =>
    (F.connection s).connection (E j) x (E i x)
  let Gamma := fun (s : ℝ) (i j l : Fin n) (z : V) =>
    theta l (c.symm z) (N s i j (c.symm z))
  let G := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x ((F.metric s).inner x)
  let H := fun (s : ℝ) (i j : Fin n) (z : V) =>
    (G s (c.symm z)).inverse (EuclideanSpace.proj j) i
  let L := fun (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
    (F.metric s).inner (c.symm z)
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)) (c.symm z))
      (E (alpha (Fin.last (r + 3))) (c.symm z))
  let tr := fun (s : ℝ) (i j k : Fin n) (z : V) =>
    ∑ p : Fin n, ∑ q : Fin n, H s p q z * L 1 s ![i,p,j,k,q] z
  let b := fun (s : ℝ) (i j v : Fin n) (z : V) =>
    -tr s i j v z - tr s j v i z + tr s v i j z
  let Q := fun (s : ℝ) (i j l : Fin n) (z : V) =>
    ∑ v : Fin n, H s l v z * b s i j v z
  let Good := fun m : ℕ => ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
      ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ B) ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
      DifferentiableAt ℝ
          (fun r => iteratedFDeriv ℝ q (Gamma r i j l) z) s ∧
        ‖deriv (fun r => iteratedFDeriv ℝ q (Gamma r i j l) z) s‖ ≤ R) ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ t ∈ Ico a T,
      ∀ z ∈ K, ∀ i j l : Fin n,
        ‖iteratedFDeriv ℝ q (Gamma t i j l) z -
            iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ R * |t - s|)
  change ∀ m : ℕ, Good m
  have hbase {z : V} (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have haI : a ∈ Ico a T := ⟨le_rfl, haT⟩
  have htime {s : ℝ} (hs : s ∈ Ico a T) : s ∈ Ioo 0 T :=
    ⟨ha.trans_le hs.1, hs.2⟩
  have hE (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have lX {x : M} (hx : x ∈ e.baseSet) (l : Fin n)
      (v : TangentSpace (𝓡 n) x) :
      theta l x v = (e.continuousLinearMapAt ℝ x v) l := by
    have hh := e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) cb hx
      (FiberBundle.extend V v) l
    rw [FiberBundle.extend_apply_self] at hh
    change theta l x v = _ at hh
    rw [hh]
    simp only [Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, cb, OrthonormalBasis.coe_toBasis_repr_apply,
      Trivialization.linearEquivAt_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    rfl
  have lC (f : M → ℝ)
      (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) :
      ContDiffOn ℝ ∞ (fun z => f (c.symm z)) c.target :=
    (hf.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
      (fun z hz => hbase hz)).contDiffOn
  have dSA (s : ℝ) (i j l : Fin n) :
      ContDiffOn ℝ ∞ (Gamma s i j l) c.target := by
    apply lC (fun y => theta l y (N s i j y))
    exact contMDiffOn_localFrameCoeff cb e.open_baseSet subset_rfl
      ((F.connection s).baN e.open_baseSet
        (E i) (E j) (hE i) (hE j)) l
  have vTB (i j l : Fin n) : ContDiffOn ℝ ∞
      (Function.uncurry (fun s => Gamma s i j l)) (Ioo 0 T ×ˢ c.target) := by
    have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (fun p : ℝ × M => TotalSpace.mk' V p.2 (N p.1 i j p.2))
        (Ico 0 T ×ˢ e.baseSet) :=
      contMDiffOn_connection_family_apply F.smooth F.connection e.open_baseSet
        (E j) (E i) (hE j) (hE i)
    have aae := (e.contMDiffOn_iff (by
      intro p hp
      change p.2 ∈ e.baseSet
      exact hp.2)).mp hN
    have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => theta l p.2 (N p.1 i j p.2))
        (Ico 0 T ×ˢ e.baseSet) := by
      apply ((EuclideanSpace.proj l : V →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
        aae.2).congr
      intro p hp
      rw [lX hp.2, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp.2]
      rfl
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × V => (p.1, c.symm p.2)) (Ioo 0 T ×ˢ c.target) :=
      contMDiffOn_fst.prodMk
        ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).comp
          contMDiffOn_snd (fun p hp => hp.2))
    have hh := hg.comp hmap (fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hbase hp.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have acg (s : ℝ) : RiemannianMetric.ahF
      (fun _ : ℝ => F.metric s) Set.univ :=
    ((F.metric s).contMDiff.comp contMDiff_snd).contMDiffOn
  have cmK (s : ℝ) (i j : Fin n) :
      ContDiffOn ℝ ∞ (H s i j) c.target := by
    have hInv : ContMDiffOn (𝓡 n) 𝓘(ℝ, (V →L[ℝ] ℝ) →L[ℝ] V) ∞
        (fun y => (G s y).inverse) e.baseSet :=
      (bI5 (acg s) x0).2.2.comp
        (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
          (fun y : M => ((0 : ℝ), y)) e.baseSet from
          contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
    apply lC (fun y => (EuclideanSpace.proj i : V →L[ℝ] ℝ)
      ((G s y).inverse (EuclideanSpace.proj j)))
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      (hInv.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have db0 (s : ℝ) (alpha : Fin 5 → Fin n) :
      ContDiffOn ℝ ∞ (L 1 s alpha) c.target := by
    apply lC (fun y => (F.metric s).inner y
      (arL (F.connection s) 1
        (fun j : Fin 4 => E (alpha j.castSucc)) y)
      (E (alpha (Fin.last 4)) y))
    exact (contMDiffOn_family_metric_pair (acg s)
      (arL (F.connection s) 1
        (fun j : Fin 4 => E (alpha j.castSucc)))
      (E (alpha (Fin.last 4)))
      (cBg (F.connection s)
        e.open_baseSet 1 _ (fun j => hE (alpha j.castSucc)))
      (hE (alpha (Fin.last 4)))).comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
  have gBh (s : ℝ) (i j k : Fin n) : ContDiffOn ℝ ∞ (tr s i j k) c.target :=
    ContDiffOn.sum (fun p _ => ContDiffOn.sum (fun q _ =>
      (cmK s p q).mul (db0 s ![i,p,j,k,q])))
  have gBi (s : ℝ) (i j v : Fin n) : ContDiffOn ℝ ∞ (b s i j v) c.target :=
    ((gBh s i j v).neg.sub (gBh s j v i)).add (gBh s v i j)
  have aBC {s : ℝ} (hs : s ∈ Ioo 0 T) {z : V} (hz : z ∈ c.target)
      (i j l : Fin n) : HasDerivAt (fun r => Gamma r i j l z) (Q s i j l z) s :=
    vOZ F
      (by simpa only [interior_Ico] using hs) x0 (c.symm z) (hbase hz) i j l
  have o5i (q : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 T) {z : V} (hz : z ∈ c.target)
      (i j l : Fin n) :
      HasDerivAt (fun r => iteratedFDeriv ℝ q (Gamma r i j l) z)
        (iteratedFDeriv ℝ q (Q s i j l) z) s := by
    have hh := jGT isOpen_Ioo c.open_target
      (fun r => Gamma r i j l) (vTB i j l) q hs hz
    have he : (fun y => deriv (fun r => Gamma r i j l y) s) =ᶠ[𝓝 z] Q s i j l := by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact (aBC hs hy i j l).deriv
    exact hh.congr_deriv (he.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds
  have hsum {d : ℕ} (f : Fin d → V → ℝ)
      (hf : ∀ i, ContDiffOn ℝ ∞ (f i) c.target)
      (z : V) (hz : z ∈ c.target) (q : ℕ) (B : ℝ)
      (hb : ∀ i, ‖iteratedFDeriv ℝ q (f i) z‖ ≤ B) :
      ‖iteratedFDeriv ℝ q (fun y => ∑ i, f i y) z‖ ≤ (d : ℝ) * B := by
    rw [iteratedFDeriv_fun_sum_apply
      (fun i _ => ((hf i).contDiffAt (c.open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
    calc
      _ ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ q (f i) z‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum (fun i _ => hb i)
      _ = (d : ℝ) * B := by simp
  have hstep (m : ℕ)
      (aeH : ∃ A : ℝ, 0 ≤ A ∧
        ∀ q < m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j l : Fin n,
          ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ A) : Good m := by
    obtain ⟨⟨BH, hBH, bpX⟩, biT⟩ :=
      o5j
        hT F hRm ha haT x0 hK aHh m aeH
    obtain ⟨BL, hBL, vTC⟩ := biT 1
    let P := (2 : ℝ) ^ m * BH * BL
    let S := (n : ℝ) * ((n : ℝ) * P)
    let Btr := S + S + S
    let R := (n : ℝ) * ((2 : ℝ) ^ m * BH * Btr)
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hS : 0 ≤ S := by dsimp only [S]; positivity
    have o5k : 0 ≤ Btr := by dsimp only [Btr]; positivity
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have vTD (q : ℕ) (hq : q ≤ m) {s : ℝ} (hs : s ∈ Ico a T)
        {z : V} (hz : z ∈ K) (p v : Fin n) (alpha : Fin 5 → Fin n) :
        ‖iteratedFDeriv ℝ q (fun y => H s p v y * L 1 s alpha y) z‖ ≤ P := by
      apply (gBk c.open_target
        (cmK s p v) (db0 s alpha) (aHh hz) q hBH hBL
        (fun k hk => bpX k (hk.trans hq) s hs z hz p v)
        (fun k hk => vTC k (hk.trans hq) s hs z hz alpha)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq) hBH) hBL
    have ik1 (q : ℕ) (hq : q ≤ m) {s : ℝ} (hs : s ∈ Ico a T)
        {z : V} (hz : z ∈ K) (i j k : Fin n) :
        ‖iteratedFDeriv ℝ q (tr s i j k) z‖ ≤ S := by
      apply hsum _ (fun p => ContDiffOn.sum (fun v _ =>
        (cmK s p v).mul (db0 s ![i,p,j,k,v]))) z (aHh hz) q ((n : ℝ) * P)
      intro p
      apply hsum _ (fun v => (cmK s p v).mul (db0 s ![i,p,j,k,v]))
        z (aHh hz) q P
      intro v
      exact vTD q hq hs hz p v ![i,p,j,k,v]
    have ik2 (q : ℕ) (hq : q ≤ m) {s : ℝ} (hs : s ∈ Ico a T)
        {z : V} (hz : z ∈ K) (i j v : Fin n) :
        ‖iteratedFDeriv ℝ q (b s i j v) z‖ ≤ Btr := by
      have hc (i j k : Fin n) : ContDiffAt ℝ q (tr s i j k) z :=
        ((gBh s i j k).contDiffAt (c.open_target.mem_nhds (aHh hz))).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)
      have hneg : iteratedFDeriv ℝ q (fun y => -tr s i j v y) z =
          -iteratedFDeriv ℝ q (tr s i j v) z := by
        simpa only [Pi.neg_def] using
          (iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := q) (f := tr s i j v) (x := z))
      dsimp only [b]
      rw [fun_iteratedFDeriv_add_apply ((hc i j v).neg.sub (hc j v i)) (hc v i j),
        fun_iteratedFDeriv_sub_apply (hc i j v).neg (hc j v i),
        hneg]
      calc
        _ ≤ ‖-iteratedFDeriv ℝ q (tr s i j v) z - iteratedFDeriv ℝ q (tr s j v i) z‖ +
            ‖iteratedFDeriv ℝ q (tr s v i j) z‖ := norm_add_le _ _
        _ ≤ (‖iteratedFDeriv ℝ q (tr s i j v) z‖ +
            ‖iteratedFDeriv ℝ q (tr s j v i) z‖) +
            ‖iteratedFDeriv ℝ q (tr s v i j) z‖ :=
          add_le_add (by
            simpa only [norm_neg] using (norm_sub_le
              (-iteratedFDeriv ℝ q (tr s i j v) z)
              (iteratedFDeriv ℝ q (tr s j v i) z))) le_rfl
        _ ≤ Btr := add_le_add (add_le_add (ik1 q hq hs hz i j v)
          (ik1 q hq hs hz j v i)) (ik1 q hq hs hz v i j)
    have bsX (q : ℕ) (hq : q ≤ m) {s : ℝ} (hs : s ∈ Ico a T)
        {z : V} (hz : z ∈ K) (i j l : Fin n) :
        ‖iteratedFDeriv ℝ q (Q s i j l) z‖ ≤ R := by
      apply hsum _ (fun v => (cmK s l v).mul (gBi s i j v))
        z (aHh hz) q ((2 : ℝ) ^ m * BH * Btr)
      intro v
      apply (gBk c.open_target
        (cmK s l v) (gBi s i j v) (aHh hz) q hBH o5k
        (fun k hk => bpX k (hk.trans hq) s hs z hz l v)
        (fun k hk => ik2 k (hk.trans hq) hs hz i j v)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq) hBH) o5k
    have z5 (q : Fin (m + 1)) (i j l : Fin n) :
        ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ z ∈ K,
          ‖iteratedFDeriv ℝ (q : ℕ) (Gamma a i j l) z‖ ≤ B0 := by
      have hc := ContinuousOn.continuousOn_iteratedFDeriv
        (dSA a i j l) c.open_target
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl (q : ℕ))
      obtain ⟨B0, hB0⟩ := hK.bddAbove_image (hc.norm.mono aHh)
      refine ⟨max B0 0, le_max_right _ _, ?_⟩
      intro z hz
      exact (hB0 (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    choose b0 hb0 aYE using z5
    let B0 := ∑ q : Fin (m + 1), ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, b0 q i j l
    have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hb0 q i j l
    have vTE (q : Fin (m + 1)) (i j l : Fin n) : b0 q i j l ≤ B0 := by
      calc
        _ ≤ ∑ l : Fin n, b0 q i j l :=
          Finset.single_le_sum (fun l _ => hb0 q i j l) (Finset.mem_univ l)
        _ ≤ ∑ j : Fin n, ∑ l : Fin n, b0 q i j l := Finset.single_le_sum
          (fun j _ => Finset.sum_nonneg fun l _ => hb0 q i j l) (Finset.mem_univ j)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, b0 q i j l := Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hb0 q i j l)
          (Finset.mem_univ i)
        _ ≤ B0 := Finset.single_le_sum
          (fun q _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            Finset.sum_nonneg fun l _ => hb0 q i j l) (Finset.mem_univ q)
    have hlip (q : ℕ) (hq : q ≤ m) {s t : ℝ} (hs : s ∈ Ico a T) (ht : t ∈ Ico a T)
        {z : V} (hz : z ∈ K) (i j l : Fin n) :
        ‖iteratedFDeriv ℝ q (Gamma t i j l) z -
            iteratedFDeriv ℝ q (Gamma s i j l) z‖ ≤ R * |t - s| := by
      have hh := (convex_Ico a T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => iteratedFDeriv ℝ q (Gamma r i j l) z)
        (f' := fun r => iteratedFDeriv ℝ q (Q r i j l) z)
        (fun r hr => (o5i q (htime hr) (aHh hz) i j l).hasDerivWithinAt)
        (fun r hr => bsX q hq hr hz i j l) hs ht
      simpa only [Real.norm_eq_abs] using hh
    refine ⟨B0 + R * (T - a), R, add_nonneg hB0 (mul_nonneg hR (sub_nonneg.mpr haT.le)),
      hR, ?_, ?_, ?_⟩
    · intro q hq s hs z hz i j l
      let qf : Fin (m + 1) := ⟨q, Nat.lt_succ_of_le hq⟩
      have hstart := (aYE qf i j l z hz).trans (vTE qf i j l)
      have hd := hlip q hq haI hs hz i j l
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hd
      calc
        ‖iteratedFDeriv ℝ q (Gamma s i j l) z‖ =
            ‖iteratedFDeriv ℝ q (Gamma a i j l) z +
              (iteratedFDeriv ℝ q (Gamma s i j l) z -
                iteratedFDeriv ℝ q (Gamma a i j l) z)‖ := by congr 1; abel
        _ ≤ ‖iteratedFDeriv ℝ q (Gamma a i j l) z‖ +
            ‖iteratedFDeriv ℝ q (Gamma s i j l) z -
              iteratedFDeriv ℝ q (Gamma a i j l) z‖ := norm_add_le _ _
        _ ≤ B0 + R * (s - a) := add_le_add hstart hd
        _ ≤ B0 + R * (T - a) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le a) hR)
    · intro q hq s hs z hz i j l
      have hd := o5i q (htime hs) (aHh hz) i j l
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      exact bsX q hq hs hz i j l
    · intro q hq s hs t ht z hz i j l
      exact hlip q hq hs ht hz i j l
  intro m
  induction m with
  | zero =>
    apply hstep 0
    refine ⟨0, le_rfl, ?_⟩
    intro q hq
    exact (Nat.not_lt_zero q hq).elim
  | succ m ih =>
    obtain ⟨B, R, hB, hR, hb, hr, hlip⟩ := ih
    apply hstep (m + 1)
    refine ⟨B, hB, ?_⟩
    intro q hq s hs z hz i j l
    exact hb q (Nat.le_of_lt_succ hq) s hs z hz i j l
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vTF
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C a : ℝ} (hT : 0 < T) (F : bY n M (Ico 0 T))
    (hRm : ∀ s ∈ Ico 0 T, ∀ x : M,
      (F.connection s).iQ x ≤ C)
    (ha : 0 < a) (haT : a < T) (x0 : M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (aHh : K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x0).target) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun (s : ℝ) (i j : Fin n) (z : V) =>
      (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    ∀ m : ℕ, ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
        ‖iteratedFDeriv ℝ q (G s i j) z‖ ≤ B) ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
        DifferentiableAt ℝ
            (fun r => iteratedFDeriv ℝ q (G r i j) z) s ∧
          ‖deriv (fun r => iteratedFDeriv ℝ q (G r i j) z) s‖ ≤ R) ∧
      (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ t ∈ Ico a T,
        ∀ z ∈ K, ∀ i j : Fin n,
          ‖iteratedFDeriv ℝ q (G t i j) z -
              iteratedFDeriv ℝ q (G s i j) z‖ ≤ R * |t - s|) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let G := fun (s : ℝ) (i j : Fin n) (z : V) =>
    (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
  let A := fun (s : ℝ) (x : M) => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x ((F.metric s).inner x)
  let H := fun (s : ℝ) (i j : Fin n) (z : V) =>
    (A s (c.symm z)).inverse (EuclideanSpace.proj j) i
  let L := fun (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
    (F.metric s).inner (c.symm z)
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)) (c.symm z))
      (E (alpha (Fin.last (r + 3))) (c.symm z))
  let tr := fun (s : ℝ) (i j : Fin n) (z : V) =>
    ∑ p : Fin n, ∑ q : Fin n, H s p q z * L 0 s ![p,i,j,q] z
  let Q := fun (s : ℝ) (i j : Fin n) (z : V) => -2 * tr s i j z
  change ∀ m : ℕ, ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
      ‖iteratedFDeriv ℝ q (G s i j) z‖ ≤ B) ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
      DifferentiableAt ℝ (fun r => iteratedFDeriv ℝ q (G r i j) z) s ∧
        ‖deriv (fun r => iteratedFDeriv ℝ q (G r i j) z) s‖ ≤ R) ∧
    (∀ q ≤ m, ∀ s ∈ Ico a T, ∀ t ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
      ‖iteratedFDeriv ℝ q (G t i j) z - iteratedFDeriv ℝ q (G s i j) z‖ ≤ R * |t - s|)
  have hbase {z : V} (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have htime {s : ℝ} (hs : s ∈ Ico a T) : s ∈ Ioo 0 T :=
    ⟨ha.trans_le hs.1, hs.2⟩
  have haI : a ∈ Ico a T := ⟨le_rfl, haT⟩
  have hE (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have lC (f : M → ℝ)
      (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) :
      ContDiffOn ℝ ∞ (fun z => f (c.symm z)) c.target :=
    (hf.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
      (fun z hz => hbase hz)).contDiffOn
  have o5l (i j : Fin n) : ContDiffOn ℝ ∞
      (Function.uncurry (fun s => G s i j)) (Ioo 0 T ×ˢ c.target) := by
    have hg := contMDiffOn_family_metric_pair F.smooth (E i) (E j) (hE i) (hE j)
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × V => (p.1, c.symm p.2)) (Ioo 0 T ×ˢ c.target) :=
      contMDiffOn_fst.prodMk
        ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).comp
          contMDiffOn_snd (fun p hp => hp.2))
    have hh := hg.comp hmap (fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hbase hp.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have vTG (s : ℝ) (hs : s ∈ Ioo 0 T) (i j : Fin n) :
      ContDiffOn ℝ ∞ (G s i j) c.target :=
    (o5l i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hs, hz⟩)
  have acg (s : ℝ) : RiemannianMetric.ahF
      (fun _ : ℝ => F.metric s) Set.univ :=
    ((F.metric s).contMDiff.comp contMDiff_snd).contMDiffOn
  have cmK (s : ℝ) (i j : Fin n) :
      ContDiffOn ℝ ∞ (H s i j) c.target := by
    have hInv : ContMDiffOn (𝓡 n) 𝓘(ℝ, (V →L[ℝ] ℝ) →L[ℝ] V) ∞
        (fun y => (A s y).inverse) e.baseSet :=
      (bI5 (acg s) x0).2.2.comp
        (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
          (fun y : M => ((0 : ℝ), y)) e.baseSet from
          contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
    apply lC (fun y => (EuclideanSpace.proj i : V →L[ℝ] ℝ)
      ((A s y).inverse (EuclideanSpace.proj j)))
    exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      (hInv.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have db0 (r : ℕ) (s : ℝ) (alpha : Fin (r + 4) → Fin n) :
      ContDiffOn ℝ ∞ (L r s alpha) c.target := by
    apply lC (fun y => (F.metric s).inner y
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)) y)
      (E (alpha (Fin.last (r + 3))) y))
    exact (contMDiffOn_family_metric_pair (acg s)
      (arL (F.connection s) r
        (fun j : Fin (r + 3) => E (alpha j.castSucc)))
      (E (alpha (Fin.last (r + 3))))
      (cBg (F.connection s)
        e.open_baseSet r _ (fun j => hE (alpha j.castSucc)))
      (hE (alpha (Fin.last (r + 3))))).comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
  have gBh (s : ℝ) (i j : Fin n) : ContDiffOn ℝ ∞ (tr s i j) c.target :=
    ContDiffOn.sum (fun p _ => ContDiffOn.sum (fun q _ =>
      (cmK s p q).mul (db0 0 s ![p,i,j,q])))
  have vTH (s : ℝ) (hs : s ∈ Ioo 0 T) (z : V) (hz : z ∈ c.target)
      (i j : Fin n) : HasDerivAt (fun r => G r i j z) (Q s i j z) s := by
    have hsint : s ∈ interior (Ico 0 T) := by simpa only [interior_Ico] using hs
    exact vO0 F hsint x0 (c.symm z) (hbase hz) i j
  have lzS (q : ℕ) (s : ℝ) (hs : s ∈ Ico a T)
      (z : V) (hz : z ∈ c.target) (i j : Fin n) :
      HasDerivAt (fun r => iteratedFDeriv ℝ q (G r i j) z)
        (iteratedFDeriv ℝ q (Q s i j) z) s := by
    have hd := jGT isOpen_Ioo c.open_target
      (fun r => G r i j) (o5l i j) q (htime hs) hz
    have he : (fun y => deriv (fun r => G r i j y) s) =ᶠ[𝓝 z] Q s i j := by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact (vTH s (htime hs) y hy i j).deriv
    exact hd.congr_deriv (he.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds
  have hsum {N : ℕ} (f : Fin N → V → ℝ)
      (hf : ∀ i, ContDiffOn ℝ ∞ (f i) c.target)
      (z : V) (hz : z ∈ c.target) (q : ℕ) (B : ℝ)
      (hb : ∀ i, ‖iteratedFDeriv ℝ q (f i) z‖ ≤ B) :
      ‖iteratedFDeriv ℝ q (fun y => ∑ i, f i y) z‖ ≤ (N : ℝ) * B := by
    rw [iteratedFDeriv_fun_sum_apply
      (fun i _ => ((hf i).contDiffAt (c.open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
    calc
      _ ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ q (f i) z‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum (fun i _ => hb i)
      _ = (N : ℝ) * B := by simp
  intro m
  obtain ⟨BG, _, hBG, _, vTI, _, _⟩ :=
    vTA hT F hRm ha haT x0 hK aHh m
  obtain ⟨⟨BH, hBH, o5m⟩, vTJ⟩ :=
    o5j
      hT F hRm ha haT x0 hK aHh m (by
        refine ⟨BG, hBG, ?_⟩
        intro q hq s hs z hz i j l
        exact vTI q (Nat.le_of_lt hq) s hs z hz i j l)
  change ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ i j : Fin n,
    ‖iteratedFDeriv ℝ q (H s i j) z‖ ≤ BH at o5m
  obtain ⟨BL, hBL, o5n⟩ := vTJ 0
  change ∀ q ≤ m, ∀ s ∈ Ico a T, ∀ z ∈ K, ∀ alpha : Fin 4 → Fin n,
    ‖iteratedFDeriv ℝ q (L 0 s alpha) z‖ ≤ BL at o5n
  let P := (2 : ℝ) ^ m * BH * BL
  let R := 2 * ((n : ℝ) * ((n : ℝ) * P))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have ik1 (q : ℕ) (hq : q ≤ m) (s : ℝ) (hs : s ∈ Ico a T)
      (z : V) (hz : z ∈ K) (i j : Fin n) :
      ‖iteratedFDeriv ℝ q (tr s i j) z‖ ≤ (n : ℝ) * ((n : ℝ) * P) := by
    apply hsum _ (fun p => ContDiffOn.sum (fun v _ =>
      (cmK s p v).mul (db0 0 s ![p,i,j,v]))) z (aHh hz) q ((n : ℝ) * P)
    intro p
    apply hsum _ (fun v => (cmK s p v).mul (db0 0 s ![p,i,j,v]))
      z (aHh hz) q P
    intro v
    apply (gBk c.open_target
      (cmK s p v) (db0 0 s ![p,i,j,v]) (aHh hz) q hBH hBL
      (fun l hl => o5m l (hl.trans hq) s hs z hz p v)
      (fun l hl => o5n l (hl.trans hq) s hs z hz ![p,i,j,v])).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq) hBH) hBL
  have jpb (q : ℕ) (hq : q ≤ m) (s : ℝ) (hs : s ∈ Ico a T)
      (z : V) (hz : z ∈ K) (i j : Fin n) :
      ‖iteratedFDeriv ℝ q (Q s i j) z‖ ≤ R := by
    change ‖iteratedFDeriv ℝ q (fun y => (-2 : ℝ) • tr s i j y) z‖ ≤ R
    rw [iteratedFDeriv_const_smul_apply' (a := (-2 : ℝ))
      (((gBh s i j).contDiffAt (c.open_target.mem_nhds (aHh hz))).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)), norm_smul]
    rw [show ‖(-2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (ik1 q hq s hs z hz i j) (by norm_num)
  have z5 (q : Fin (m + 1)) (i j : Fin n) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ K, ‖iteratedFDeriv ℝ q.1 (G a i j) z‖ ≤ B := by
    have hc := ContinuousOn.continuousOn_iteratedFDeriv
      (vTG a ⟨ha, haT⟩ i j) c.open_target
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl q.1)
    obtain ⟨B, hB⟩ := hK.bddAbove_image (hc.norm.mono aHh)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro z hz
    exact (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  choose init gtL vTK using z5
  let B0 := ∑ q : Fin (m + 1), ∑ i : Fin n, ∑ j : Fin n, init q i j
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg (fun q _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => gtL q i j)))
  have vTL (q : Fin (m + 1)) (i j : Fin n) : init q i j ≤ B0 := by
    calc
      _ ≤ ∑ v : Fin n, init q i v :=
        Finset.single_le_sum (fun v _ => gtL q i v) (Finset.mem_univ j)
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, init q u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg
          (fun v _ => gtL q u v)) (Finset.mem_univ i)
      _ ≤ B0 := Finset.single_le_sum (fun p _ => Finset.sum_nonneg
        (fun u _ => Finset.sum_nonneg (fun v _ => gtL p u v))) (Finset.mem_univ q)
  have vTM (q : ℕ) (hq : q ≤ m) (z : V) (hz : z ∈ K) (i j : Fin n) :
      ‖iteratedFDeriv ℝ q (G a i j) z‖ ≤ B0 :=
    (vTK ⟨q, Nat.lt_succ_of_le hq⟩ i j z hz).trans (vTL _ i j)
  have zO (q : ℕ) (hq : q ≤ m) (s : ℝ) (hs : s ∈ Ico a T)
      (t : ℝ) (ht : t ∈ Ico a T) (z : V) (hz : z ∈ K) (i j : Fin n) :
      ‖iteratedFDeriv ℝ q (G t i j) z - iteratedFDeriv ℝ q (G s i j) z‖ ≤
        R * |t - s| := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (lzS q r hr z (aHh hz) i j).hasDerivWithinAt)
      (fun r hr => jpb q hq r hr z hz i j) (convex_Ico a T) hs ht
    simpa only [Real.norm_eq_abs] using hh
  refine ⟨B0 + R * (T - a), R,
    add_nonneg hB0 (mul_nonneg hR (sub_nonneg.mpr haT.le)), hR, ?_, ?_, zO⟩
  · intro q hq s hs z hz i j
    calc
      _ ≤ ‖iteratedFDeriv ℝ q (G a i j) z‖ +
          ‖iteratedFDeriv ℝ q (G s i j) z - iteratedFDeriv ℝ q (G a i j) z‖ :=
        norm_le_norm_add_norm_sub' _ _
      _ ≤ B0 + R * |s - a| := add_le_add (vTM q hq z hz i j)
        (zO q hq a haI s hs z hz i j)
      _ ≤ B0 + R * (T - a) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hs.2.le a) hR)
  · intro q hq s hs z hz i j
    refine ⟨(lzS q s hs z (aHh hz) i j).differentiableAt, ?_⟩
    rw [(lzS q s hs z (aHh hz) i j).deriv]
    exact jpb q hq s hs z hz i j
end vTz
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
section lyI
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
theorem lyE
    {n dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    ∀ (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
      (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
      (R R' : (t : ℝ) → (x : M) → BS x),
      (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
      (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
      ∀ x0 : M,
        let c := chartAt V x0
        let eT := trivializationAt V (TangentSpace (𝓡 n)) x0
        let eH := trivializationAt FH BH x0
        let eA := trivializationAt FA BA x0
        let eS := trivializationAt FS BS x0
        let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
        let frame := fun i x => eT.symmL ℝ x (e i)
        let G := fun (g : ℝ → RiemannianMetric n M) (p : ℝ × V) =>
          (eH (TotalSpace.mk' FH (c.symm p.2) ((g p.1).inner (c.symm p.2)))).2
        let ai := fun g p i d => ((G g p).inverse (EuclideanSpace.proj d)) i
        let gamma := fun (g : ℝ → RiemannianMetric n M)
          (D : (t : ℝ) → aO (g t)) (p : ℝ × V) i j l =>
          (eT.continuousLinearMapAt ℝ (c.symm p.2)
            ((D p.1).connection (frame j) (c.symm p.2) (frame i (c.symm p.2)))) l
        let aZz := fun p : ℝ × V => (eH (TotalSpace.mk' FH (c.symm p.2)
          ((F.metric p.1).inner (c.symm p.2) - (F'.metric p.1).inner (c.symm p.2)))).2
        let bI4 := fun p : ℝ × V => (eA (TotalSpace.mk' FA (c.symm p.2)
          (CovariantDerivative.difference (F.connection p.1).connection
            (F'.connection p.1).connection (c.symm p.2)))).2
        let bAI := fun p : ℝ × V => (eS (TotalSpace.mk' FS (c.symm p.2)
          (R p.1 (c.symm p.2) - R' p.1 (c.symm p.2)))).2
        let bfS := fun p : ℝ × V =>
          (eS (TotalSpace.mk' FS (c.symm p.2) (R p.1 (c.symm p.2)))).2
        let aPU := fun p : ℝ × V =>
          (eS (TotalSpace.mk' FS (c.symm p.2) (R' p.1 (c.symm p.2)))).2
        let raw := fun (T : FS) l j k m => (T (e j) (e k) (e m)) l
        let ag := fun (A : FA) i j l => (A (e j) (e i)) l
        let act := fun (g : Fin n → Fin n → Fin n → ℝ)
          (T : Fin n → Fin n → Fin n → Fin n → ℝ) d l j k m =>
            ∑ p : Fin n, (g d p l * T p j k m - g d j p * T l p k m -
              g d k p * T l j p m - g d m p * T l j k p)
        let div := fun (g : Fin n → Fin n → Fin n → ℝ)
          (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) l j k m =>
            ∑ i : Fin n, (act g (T i) i l j k m + ∑ p, g i p i * T p l j k m)
        let kp := fun (p : ℝ × V) d l j k m =>
          fderiv ℝ (fun z => raw (aPU (p.1, z)) l j k m) p.2 (e d) +
            act (gamma F'.metric F'.connection p) (raw (aPU p)) d l j k m
        let vp := fun p i l j k m => ∑ d, ai F'.metric p i d * kp p d l j k m
        let w := fun p i l j k m => ∑ d : Fin n,
          (ai F.metric p i d * act (gamma F.metric F.connection p)
              (raw (bAI p)) d l j k m +
            -((G F.metric p).inverse
              (aZz p ((G F'.metric p).inverse (EuclideanSpace.proj d)))) i *
                kp p d l j k m +
            ai F.metric p i d * act (ag (bI4 p)) (raw (aPU p)) d l j k m)
        let fS := fun i p => qS (bAI p) i
        let principal := fun (p : ℝ × V) i l j k m =>
          ∑ d, ai F.metric p i d * ∑ β : Fin dS,
            raw (qS.symm (EuclideanSpace.single β 1)) l j k m *
              fderiv ℝ (fun z => fS β (p.1, z)) p.2 (e d)
        let B : Fin n → Fin n → Fin n → Fin n → FS := fun l j k m =>
          (EuclideanSpace.proj j).smulRight ((EuclideanSpace.proj k).smulRight
            ((EuclideanSpace.proj m).smulRight (e l)))
        let contract := fun (T : Fin n → Fin n → Fin n → Fin n → ℝ) α =>
          ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α * T l j k m
        let U := fun p α i => contract (w p i) α
        let W := fun p α => contract
          (div (gamma F.metric F.connection p) (principal p + w p) +
            div (ag (bI4 p)) (vp p)) α
        let ric := fun (T : FS) u v => ∑ k, (T (e k) u v) k
        let a6G := fun (A : (V →L[ℝ] ℝ) →L[ℝ] V) (T : FS) l j k m =>
          (∑ i : Fin n, ∑ d : Fin n, (A (EuclideanSpace.proj d)) i •
            (T (T (e j) (e k) (e i)) (e d) (e m) -
              (2 : ℝ) • T (e k) (e i) (T (e d) (e j) (e m)) +
              (2 : ℝ) • T (e i) (e j) (T (e k) (e d) (e m)) +
              ric T (T (e j) (e k) (e m)) (e i) • e d -
              ric T (e j) (e i) • T (e d) (e k) (e m) -
              ric T (e k) (e i) • T (e j) (e d) (e m) -
              ric T (e m) (e i) • T (e j) (e k) (e d))) l
        let fQ3 := fun p α => contract
          (a6G (G F.metric p).inverse (bfS p) -
            a6G (G F'.metric p).inverse (aPU p)) α
        ∀ t ∈ interior (J ∩ J'),
          (∀ α i, ContDiffOn ℝ 1 (fun z => U (t, z) α i) c.target) ∧
          (∀ α, ContinuousOn (fun z => W (t, z) α + fQ3 (t, z) α) c.target) ∧
          (∀ α, ∀ z ∈ c.target,
            fderiv ℝ (fS α) (t, z) (1, 0) =
              (∑ i, fderiv ℝ (fun y => ∑ d, ai F.metric (t, y) i d *
                fderiv ℝ (fun z => fS α (t, z)) y (e d)) z (e i)) +
              (∑ i, fderiv ℝ (fun y => U (t, y) α i) z (e i)) +
              (W (t, z) α + fQ3 (t, z) α))
 := by
  classical
  intro V
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  intro FH FA FS BH BA BS
  let : NormedAddCommGroup FH := inferInstance
  let : NormedSpace ℝ FH := inferInstance
  let : NormedAddCommGroup FA := inferInstance
  let : NormedSpace ℝ FA := inferInstance
  let : NormedAddCommGroup FS := inferInstance
  let : NormedSpace ℝ FS := inferInstance
  let : ∀ x, AddCommGroup (BH x) := inferInstance
  let : ∀ x, Module ℝ (BH x) := inferInstance
  let : ∀ x, AddCommGroup (BA x) := inferInstance
  let : ∀ x, Module ℝ (BA x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  intro qS J J' F F' R R' hR hR' x0
  intro c eT eH eA eS e frame G ai gamma aZz bI4 bAI bfS aPU
  intro raw ag act div kp vp w fS principal B contract U W ric a6G fQ3
  intro t ht
  have htF : t ∈ interior J := (interior_mono inter_subset_left) ht
  have o3v : t ∈ interior J' := (interior_mono inter_subset_right) ht
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let theta := eT.localFrameCoeff (𝓡 n) b
  have hbase (z : V) (hz : z ∈ c.target) : c.symm z ∈ eT.baseSet := by
    simpa only [eT, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hframe : eT.localFrame b = frame := by
    funext i x
    by_cases hx : x ∈ eT.baseSet
    · calc
        eT.localFrame b i x = eT.basisAt b hx i :=
          eT.localFrame_apply_of_mem_baseSet b hx
        _ = eT.symm x (e i) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply, e]
        _ = frame i x := (eT.symmL_apply hx _).symm
    · rw [eT.localFrame_apply_of_notMem b hx]
      exact (eT.symmL_apply_of_notMem hx (e i)).symm
  have lX (x : M) (hx : x ∈ eT.baseSet) (i : Fin n)
      (v : TangentSpace (𝓡 n) x) :
      theta i x v = (eT.continuousLinearMapAt ℝ x v) i := by
    have hh := eT.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) b hx
      (FiberBundle.extend V v) i
    rw [FiberBundle.extend_apply_self] at hh
    change theta i x v = _ at hh
    rw [hh]
    simp only [Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      Trivialization.linearEquivAt_apply, Trivialization.continuousLinearMapAt_apply]
    rw [eT.linearMapAt_def_of_mem hx]
    rfl
  have oq (x : M) (hx : x ∈ eT.baseSet) (T : BS x) (u v w : V) :
      (eS (TotalSpace.mk' FS x T)).2 u v w =
        eT.continuousLinearMapAt ℝ x
          (T (eT.symmL ℝ x u) (eT.symmL ℝ x v) (eT.symmL ℝ x w)) := by
    have dSt : x ∈ (trivializationAt (V →L[ℝ] V)
        (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) x0).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, hx⟩
    dsimp only [eS]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
      hx hx dSt]
    rw [Trivialization.linearMapAt_apply, if_pos dSt, hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n)) V
      (TangentSpace (𝓡 n)) x0 x x0 x (T (eT.symm x u) (eT.symm x v)) w = _
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.symmL_apply (R := ℝ) eT hx u,
      Trivialization.symmL_apply (R := ℝ) eT hx v,
      Trivialization.symmL_apply (R := ℝ) eT hx w]
  have d7 (g : ℝ → RiemannianMetric n M) (s : ℝ) (z : V)
      (hz : z ∈ c.target) (u v : V) :
      G g (s, z) u v = (g s).inner (c.symm z)
        (eT.symmL ℝ (c.symm z) u) (eT.symmL ℝ (c.symm z) v) := by
    dsimp only [G, eH]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) (hbase z hz) (hbase z hz) (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) u,
      ← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) v]
    simp only [Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have hInv (g : ℝ → RiemannianMetric n M) (s : ℝ) (z : V)
      (hz : z ∈ c.target) : (G g (s, z)).IsInvertible := by
    apply d7Y
    intro v hv
    rw [d7 g s z hz]
    apply (g s).pos
    intro heq
    have hh := congrArg (eT.continuousLinearMapAt ℝ (c.symm z)) heq
    rw [Trivialization.continuousLinearMapAt_symmL eT (hbase z hz), map_zero] at hh
    exact hv hh
  have gAX (s : ℝ) (z : V) (hz : z ∈ c.target) :
      aZz (s, z) = G F.metric (s, z) - G F'.metric (s, z) := by
    ext u v
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      d7 F.metric s z hz, d7 F'.metric s z hz]
    dsimp only [aZz, eH]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) (hbase z hz) (hbase z hz) (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) u,
      ← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) v]
    simp only [Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
      ContinuousLinearMap.sub_apply]
  have jGW (v w : V) (i : Fin n) : (v - w) i = v i - w i := rfl
  have ikh (s : ℝ) (z : V) (hz : z ∈ c.target) (i d : Fin n) :
      ai F.metric (s, z) i d - ai F'.metric (s, z) i d =
        -((G F.metric (s, z)).inverse
          (aZz (s, z) ((G F'.metric (s, z)).inverse (EuclideanSpace.proj d)))) i := by
    rw [gAX s z hz]
    dsimp only [ai]
    simp only [ContinuousLinearMap.sub_apply, map_sub,
      (hInv F'.metric s z hz).self_apply_inverse,
      (hInv F.metric s z hz).inverse_apply_self, jGW]
    ring
  have hSsub (s : ℝ) (z : V) (hz : z ∈ c.target) :
      bAI (s, z) = bfS (s, z) - aPU (s, z) := by
    have hxS : c.symm z ∈ eS.baseSet := by
      simp only [eS, FS, BS, hom_trivializationAt_baseSet]
      exact ⟨hbase z hz, hbase z hz, hbase z hz, hbase z hz⟩
    dsimp only [bAI, bfS, aPU]
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) eS _ hxS, map_sub]
    rfl
  have z8 (s : ℝ) (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      raw (bfS (s, z)) l j k m =
        theta l (c.symm z) ((F.connection s).curvature (c.symm z)
          (frame j (c.symm z)) (frame k (c.symm z)) (frame m (c.symm z))) := by
    dsimp only [raw, bfS]
    rw [oq _ (hbase z hz), lX _ (hbase z hz), hR]
  have dbQ (s : ℝ) (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      raw (aPU (s, z)) l j k m =
        theta l (c.symm z) ((F'.connection s).curvature (c.symm z)
          (frame j (c.symm z)) (frame k (c.symm z)) (frame m (c.symm z))) := by
    dsimp only [raw, aPU]
    rw [oq _ (hbase z hz), lX _ (hbase z hz), hR']
  have hag (s : ℝ) (z : V) (hz : z ∈ c.target) (i j l : Fin n) :
      ag (bI4 (s, z)) i j l =
        gamma F.metric F.connection (s, z) i j l -
          gamma F'.metric F'.connection (s, z) i j l := by
    have hf := eT.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b j
    rw [hframe] at hf
    have hfj := (hf.contMDiffAt (eT.open_baseSet.mem_nhds (hbase z hz))).mdifferentiableAt
      (by simp)
    have hh := IsCovariantDerivativeOn.difference_apply
      (F.connection s).connection.isCovariantDerivativeOnUniv
      (F'.connection s).connection.isCovariantDerivativeOnUniv
      (mem_univ (c.symm z)) hfj
    change CovariantDerivative.difference (F.connection s).connection
      (F'.connection s).connection (c.symm z) (frame j (c.symm z)) =
        (F.connection s).connection (frame j) (c.symm z) -
          (F'.connection s).connection (frame j) (c.symm z) at hh
    dsimp only [ag, bI4, eA]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := TangentSpace (𝓡 n)) (hbase z hz) (hbase z hz) (hbase z hz)]
    rw [← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) (e j),
      ← Trivialization.symmL_apply (R := ℝ) eT (hbase z hz) (e i)]
    change (eT.continuousLinearMapAt ℝ (c.symm z)
      (CovariantDerivative.difference (F.connection s).connection
        (F'.connection s).connection (c.symm z) (frame j (c.symm z))
        (frame i (c.symm z)))) l = _
    have hh' := congrArg (fun L : TangentSpace (𝓡 n) (c.symm z) →L[ℝ]
        TangentSpace (𝓡 n) (c.symm z) => L (frame i (c.symm z))) hh
    have hc := congrArg (fun v : TangentSpace (𝓡 n) (c.symm z) =>
      (eT.continuousLinearMapAt ℝ (c.symm z) v) l) hh'
    simpa only [ContinuousLinearMap.sub_apply, map_sub, jGW, gamma] using hc
  have btG : c.source ⊆ eS.baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx, hx⟩
  obtain ⟨R0, hR0, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R1, hR1, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R0 = R := by
    funext s x
    ext u v w
    exact (hR0 s x u v w).trans (hR s x u v w).symm
  have dCQ : R1 = R' := by
    funext s x
    ext u v w
    exact (hR1 s x u v w).trans (hR' s x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  have eRi : ContDiffOn ℝ ∞ (fun p => qS (bfS p)) (J ×ˢ c.target) :=
    bvS (E := BS) qS R b6h x0 btG
  have o3w : ContDiffOn ℝ ∞ (fun p => qS (aPU p)) (J' ×ˢ c.target) :=
    bvS (E := BS) qS R' bXj x0 btG
  have dO7 : ContDiffOn ℝ ∞ (fun p => qS (bAI p)) ((J ∩ J') ×ˢ c.target) := by
    apply ((eRi.mono (Set.prod_mono inter_subset_left subset_rfl)).sub
      (o3w.mono (Set.prod_mono inter_subset_right subset_rfl))).congr
    intro p hp
    rw [hSsub p.1 p.2 hp.2, map_sub]
  have dSu (α : Fin dS) : ContDiffOn ℝ ∞ (fS α) ((J ∩ J') ×ˢ c.target) := by
    simpa only [fS, Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn dO7
  have lyJ : ContDiffOn ℝ ∞ (fun z => bfS (t, z)) c.target := by
    have hh := (qS.symm.contDiff.comp_contDiffOn eRi).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨interior_subset htF, hz⟩)
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, id_eq] using hh
  have lyK : ContDiffOn ℝ ∞ (fun z => aPU (t, z)) c.target := by
    have hh := (qS.symm.contDiff.comp_contDiffOn o3w).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨interior_subset o3v, hz⟩)
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, id_eq] using hh
  have hqS (T : FS) : T = ∑ β : Fin dS,
      qS T β • qS.symm (EuclideanSpace.single β 1) := by
    have hb : qS T = ∑ β : Fin dS, qS T β • EuclideanSpace.single β 1 := by
      simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
        ((PiLp.basisFun 2 ℝ (Fin dS)).sum_repr (qS T)).symm
    calc
      T = qS.symm (qS T) := (qS.symm_apply_apply T).symm
      _ = qS.symm (∑ β, qS T β • EuclideanSpace.single β 1) := congrArg qS.symm hb
      _ = _ := by simp only [map_sum, map_smul]
  have vOt (z : V) (l j k m : Fin n) :
      raw (bAI (t, z)) l j k m = ∑ β : Fin dS,
        raw (qS.symm (EuclideanSpace.single β 1)) l j k m * fS β (t, z) := by
    have hh := congrArg (fun T : FS => (EuclideanSpace.proj l) (T (e j) (e k) (e m)))
      (hqS (bAI (t, z)))
    simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul,
      EuclideanSpace.coe_proj] at hh
    simpa only [raw, fS, mul_comm] using hh
  have hfS (β : Fin dS) : ContDiffOn ℝ ∞ (fun z => fS β (t, z)) c.target := by
    exact (dSu β).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨interior_subset ht, hz⟩)
  have vOu (z : V) (hz : z ∈ c.target) (d l j k m : Fin n) :
      fderiv ℝ (fun y => raw (bAI (t, y)) l j k m) z (e d) =
        ∑ β : Fin dS, raw (qS.symm (EuclideanSpace.single β 1)) l j k m *
          fderiv ℝ (fun y => fS β (t, y)) z (e d) := by
    have heq : (fun y => raw (bAI (t, y)) l j k m) =
        (fun y => ∑ β : Fin dS, raw (qS.symm (EuclideanSpace.single β 1)) l j k m *
          fS β (t, y)) := funext (fun y => vOt y l j k m)
    rw [heq]
    have hh := HasFDerivAt.fun_sum (u := Finset.univ) (fun β _ =>
      (((hfS β).contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_mul
        (raw (qS.symm (EuclideanSpace.single β 1)) l j k m))
    simpa only [sum_apply, smul_apply, smul_eq_mul] using
      congrArg (fun L => L (e d)) hh.fderiv
  have aCM (z : V) (hz : z ∈ c.target) (i l j k m : Fin n) :
      principal (t, z) i l j k m = ∑ d,
        ai F.metric (t, z) i d *
          fderiv ℝ (fun y => raw (bAI (t, y)) l j k m) z (e d) := by
    dsimp only [principal]
    apply Finset.sum_congr rfl
    intro d _
    rw [vOu z hz d l j k m]
  have vOv (g : Fin n → Fin n → Fin n → ℝ)
      (T T' : FS) (d l j k m : Fin n) :
      act g (raw (T - T')) d l j k m =
        act g (raw T) d l j k m - act g (raw T') d l j k m := by
    dsimp only [act, raw]
    simp only [ContinuousLinearMap.sub_apply, jGW, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have vOw (g g' : Fin n → Fin n → Fin n → ℝ)
      (T : FS) (d l j k m : Fin n) :
      act (g - g') (raw T) d l j k m =
        act g (raw T) d l j k m - act g' (raw T) d l j k m := by
    dsimp only [act]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have lyL (l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => raw (bfS (t, z)) l j k m) c.target := by
    exact (EuclideanSpace.proj l).contDiff.comp_contDiffOn
      (((lyJ.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have jGX (l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => raw (aPU (t, z)) l j k m) c.target := by
    exact (EuclideanSpace.proj l).contDiff.comp_contDiffOn
      (((lyK.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have vOx (z : V) (hz : z ∈ c.target) (d l j k m : Fin n) :
      fderiv ℝ (fun y => raw (bAI (t, y)) l j k m) z (e d) =
        fderiv ℝ (fun y => raw (bfS (t, y)) l j k m) z (e d) -
          fderiv ℝ (fun y => raw (aPU (t, y)) l j k m) z (e d) := by
    have heq : (fun y => raw (bAI (t, y)) l j k m) =ᶠ[𝓝 z]
        (fun y => raw (bfS (t, y)) l j k m - raw (aPU (t, y)) l j k m) := by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      rw [hSsub t y hy]
      simp only [raw, ContinuousLinearMap.sub_apply, jGW]
    rw [heq.fderiv_eq]
    rw [fderiv_fun_sub
      (((lyL l j k m).contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp))
      (((jGX l j k m).contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp))]
    rfl
  let vF := fun z i l j k m => ∑ d,
    ai F.metric (t, z) i d *
      (fderiv ℝ (fun y => raw (bfS (t, y)) l j k m) z (e d) +
        act (gamma F.metric F.connection (t, z)) (raw (bfS (t, z))) d l j k m)
  have aVp (z : V) (hz : z ∈ c.target) (i l j k m : Fin n) :
      vF z i l j k m - vp (t, z) i l j k m - principal (t, z) i l j k m =
        w (t, z) i l j k m := by
    rw [aCM z hz i l j k m]
    dsimp only [vF, vp, kp, w]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [vOx z hz d l j k m, hSsub t z hz,
      vOv, ← ikh t z hz i d]
    have ha : ag (bI4 (t, z)) =
        gamma F.metric F.connection (t, z) - gamma F'.metric F'.connection (t, z) := by
      funext i j l
      exact hag t z hz i j l
    rw [ha, vOw]
    ring
  have iki (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (frame i)) eT.baseSet := by
    rw [← hframe]
    exact eT.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  let N := fun {g : RiemannianMetric n M} (D : aO g)
      (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let gAY := fun {g : RiemannianMetric n M} (D : aO g)
      (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let o3y := fun {g : RiemannianMetric n M} (D : aO g)
      (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N D P (gAY D A B C) y - gAY D (N D P A) B C y -
      gAY D A (N D P B) C y - gAY D A B (N D P C) y
  let rho := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (l j k m : Fin n) =>
    theta l (c.symm z) (gAY D (frame j) (frame k) (frame m) (c.symm z))
  let vg := fun (g : ℝ → RiemannianMetric n M) (D : (s : ℝ) → aO (g s))
      (s : ℝ) (z : V) (i l j k m : Fin n) =>
    theta l (c.symm z) (∑ d, ai g (s, z) i d •
      o3y (D s) (frame d) (frame j) (frame k) (frame m) (c.symm z))
  let fiP := fun (RR : (s : ℝ) → (x : M) → BS x) (p : ℝ × V) =>
    (eS (TotalSpace.mk' FS (c.symm p.2) (RR p.1 (c.symm p.2)))).2
  have jD {JJ : Set ℝ} (FF : bY n M JJ)
      (RR : (s : ℝ) → (x : M) → BS x)
      (hRR : ∀ s x u v w, RR s x u v w = (FF.connection s).curvature x u v w)
      (s : ℝ) (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      rho (FF.connection s) z l j k m = raw (fiP RR (s, z)) l j k m := by
    dsimp only [rho, gAY, raw, fiP]
    rw [oq _ (hbase z hz), lX _ (hbase z hz), hRR]
    exact congrArg (fun v => (eT.continuousLinearMapAt ℝ (c.symm z) v) l)
      (bSd (FF.connection s) eT.open_baseSet
        (frame j) (frame k) (frame m) (iki j) (iki k)
        (iki m) (hbase z hz)).symm
  have hvg {JJ : Set ℝ} (FF : bY n M JJ)
      (RR : (s : ℝ) → (x : M) → BS x)
      (hRR : ∀ s x u v w, RR s x u v w = (FF.connection s).curvature x u v w)
      (s : ℝ) (z : V) (hz : z ∈ c.target) (i l j k m : Fin n) :
      vg FF.metric FF.connection s z i l j k m =
        ∑ d, ai FF.metric (s, z) i d *
          (fderiv ℝ (fun y => raw (fiP RR (s, y)) l j k m) z (e d) +
            act (gamma FF.metric FF.connection (s, z))
              (raw (fiP RR (s, z))) d l j k m) := by
    dsimp only [vg]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    have hc := vOy (FF.connection s) x0 z hz d l j k m
    dsimp only at hc
    rw [hframe] at hc
    change theta l (c.symm z)
      (o3y (FF.connection s) (frame d) (frame j) (frame k) (frame m) (c.symm z)) =
      fderiv ℝ (fun y => rho (FF.connection s) y l j k m) z (e d) +
        act (fun i j l => theta l (c.symm z)
          ((FF.connection s).connection (frame j) (c.symm z) (frame i (c.symm z))))
          (rho (FF.connection s) z) d l j k m at hc
    have hg : (fun i j l => theta l (c.symm z)
        ((FF.connection s).connection (frame j) (c.symm z) (frame i (c.symm z)))) =
          gamma FF.metric FF.connection (s, z) := by
      funext i j l
      exact lX _ (hbase z hz) l _
    have hv : rho (FF.connection s) z = raw (fiP RR (s, z)) := by
      funext l j k m
      exact jD FF RR hRR s z hz l j k m
    have heq : (fun y => rho (FF.connection s) y l j k m) =ᶠ[𝓝 z]
        (fun y => raw (fiP RR (s, y)) l j k m) := by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact jD FF RR hRR s y hy l j k m
    rw [hg, hv, heq.fderiv_eq] at hc
    exact hc
  let sigma := fun s z l j k m => rho (F.connection s) z l j k m -
    rho (F'.connection s) z l j k m
  let P := fun z i l j k m => ∑ d, ai F.metric (t, z) i d *
    fderiv ℝ (fun y => sigma t y l j k m) z (e d)
  let gAZ := fun z i l j k m =>
    vg F.metric F.connection t z i l j k m -
      vg F'.metric F'.connection t z i l j k m - P z i l j k m
  have oO (s : ℝ) (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      sigma s z l j k m = raw (bAI (s, z)) l j k m := by
    dsimp only [sigma]
    rw [jD F R hR s z hz, jD F' R' hR' s z hz, hSsub s z hz]
    simp only [raw, ContinuousLinearMap.sub_apply, PiLp.sub_apply]
    rfl
  have hP (z : V) (hz : z ∈ c.target) (i l j k m : Fin n) :
      P z i l j k m = principal (t, z) i l j k m := by
    rw [aCM z hz]
    dsimp only [P]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    have heq : (fun y => sigma t y l j k m) =ᶠ[𝓝 z]
        (fun y => raw (bAI (t, y)) l j k m) := by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact oO t y hy l j k m
    rw [heq.fderiv_eq]
  have jGY (z : V) (hz : z ∈ c.target) (i l j k m : Fin n) :
      gAZ z i l j k m = w (t, z) i l j k m := by
    dsimp only [gAZ]
    rw [hvg F R hR t z hz, hvg F' R' hR' t z hz, hP z hz]
    exact aVp z hz i l j k m
  let Qg := fun (g : ℝ → RiemannianMetric n M) (D : (s : ℝ) → aO (g s))
      (s : ℝ) (z : V) (l j k m : Fin n) =>
    let x := c.symm z
    let T := (D s).curvature x
    let u := frame j x
    let v := frame k x
    let r := frame m x
    theta l x (∑ i : Fin n, ∑ d : Fin n, ai g (s, z) i d •
      (T (T u v (frame i x)) (frame d x) r -
        (2 : ℝ) • T v (frame i x) (T (frame d x) u r) +
        (2 : ℝ) • T (frame i x) u (T v (frame d x) r) +
        (D s).e4 x (T u v r) (frame i x) • frame d x -
        (D s).e4 x u (frame i x) • T (frame d x) v r -
        (D s).e4 x v (frame i x) • T u (frame d x) r -
        (D s).e4 x r (frame i x) • T u v (frame d x)))
  have hQg {JJ : Set ℝ} (FF : bY n M JJ)
      (RR : (s : ℝ) → (x : M) → BS x)
      (hRR : ∀ s x u v w, RR s x u v w = (FF.connection s).curvature x u v w)
      (s : ℝ) (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      Qg FF.metric FF.connection s z l j k m =
        a6G (G FF.metric (s, z)).inverse (fiP RR (s, z)) l j k m := by
    let A := eT.linearEquivAt ℝ (c.symm z) (hbase z hz)
    have hf (i : Fin n) : A (frame i (c.symm z)) = e i := by
      dsimp only [frame]
      rw [eT.symmL_apply (hbase z hz)]
      exact A.apply_symm_apply (e i)
    have hh := vOz (FF.connection s)
      x0 (c.symm z) (hbase z hz) (RR s (c.symm z)) (hRR s (c.symm z))
      (frame j (c.symm z)) (frame k (c.symm z)) (frame m (c.symm z))
    dsimp only at hh
    rw [hframe] at hh
    change A _ = _ at hh
    dsimp only [A, eT, V, e] at hf
    simp only [hf] at hh
    have hscalar := congrArg (fun v : V => (EuclideanSpace.proj l) v) hh
    dsimp only [Qg]
    rw [lX _ (hbase z hz)]
    rw [Trivialization.continuousLinearMapAt_apply, eT.linearMapAt_def_of_mem (hbase z hz)]
    simpa only [Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_mem, LinearEquiv.coe_coe,
      G, eH, hom_trivializationAt_apply,
      ai, a6G, ric, fiP, eS, FS, BS, FH, BH, A, e, V,
      EuclideanSpace.coe_proj] using hscalar
  let Gamma := fun {g : RiemannianMetric n M} (D : aO g)
      (z : V) (i j l : Fin n) =>
    theta l (c.symm z) (D.connection (frame j) (c.symm z) (frame i (c.symm z)))
  have ahj (g : ℝ → RiemannianMetric n M) (D : (s : ℝ) → aO (g s))
      (s : ℝ) (z : V) (hz : z ∈ c.target) :
      Gamma (D s) z = gamma g D (s, z) := by
    funext i j l
    exact lX _ (hbase z hz) l _
  let action := fun (B : Fin n → Fin n → Fin n → ℝ)
      (v : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (l j k m : Fin n) =>
    ∑ i, ∑ p, (B i p i * v p l j k m + B i p l * v i p j k m -
      B i j p * v i l p k m - B i k p * v i l j p m - B i m p * v i l j k p)
  have afT (B : Fin n → Fin n → Fin n → ℝ)
      (v : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) : action B v = div B v := by
    funext l j k m
    dsimp only [action, div, act]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have vOA (z : V) (hz : z ∈ c.target) (l j k m : Fin n) :
      HasDerivAt (fun s => raw (bAI (s, z)) l j k m)
        ((∑ i, fderiv ℝ (fun y => principal (t, y) i l j k m) z (e i)) +
          (∑ i, fderiv ℝ (fun y => w (t, y) i l j k m) z (e i)) +
          (div (gamma F.metric F.connection (t, z))
              (principal (t, z) + w (t, z)) l j k m +
            div (ag (bI4 (t, z))) (vp (t, z)) l j k m +
            a6G (G F.metric (t, z)).inverse (bfS (t, z)) l j k m -
            a6G (G F'.metric (t, z)).inverse (aPU (t, z)) l j k m)) t := by
    have hs := vOB
      F F' htF o3v x0 z hz l j k m
    dsimp only at hs
    rw [hframe] at hs
    change HasDerivAt (fun s => sigma s z l j k m)
      ((∑ i, fderiv ℝ (fun y => P y i l j k m) z (e i)) +
        (∑ i, fderiv ℝ (fun y => gAZ y i l j k m) z (e i)) +
        (action (Gamma (F.connection t) z)
            (fun i l j k m => P z i l j k m + gAZ z i l j k m) l j k m +
          action (Gamma (F.connection t) z - Gamma (F'.connection t) z)
            (vg F'.metric F'.connection t z) l j k m +
          Qg F.metric F.connection t z l j k m - Qg F'.metric F'.connection t z l j k m)) t at hs
    have hPd (i : Fin n) :
        fderiv ℝ (fun y => P y i l j k m) z =
          fderiv ℝ (fun y => principal (t, y) i l j k m) z := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact hP y hy i l j k m
    have hUd (i : Fin n) :
        fderiv ℝ (fun y => gAZ y i l j k m) z =
          fderiv ℝ (fun y => w (t, y) i l j k m) z := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact jGY y hy i l j k m
    have hsum : (fun i l j k m => P z i l j k m + gAZ z i l j k m) =
        principal (t, z) + w (t, z) := by
      funext i l j k m
      rw [hP z hz, jGY z hz]
      rfl
    have vOC : vg F'.metric F'.connection t z = vp (t, z) := by
      funext i l j k m
      exact hvg F' R' hR' t z hz i l j k m
    have vOD : Gamma (F.connection t) z - Gamma (F'.connection t) z =
        ag (bI4 (t, z)) := by
      rw [ahj F.metric F.connection t z hz, ahj F'.metric F'.connection t z hz]
      funext i j l
      exact (hag t z hz i j l).symm
    rw [vOD] at hs
    simp only [hPd, hUd, hsum, vOC, ahj F.metric F.connection t z hz,
      afT, hQg F R hR t z hz, hQg F' R' hR' t z hz] at hs
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun s => (oO s z hz l j k m).symm))
  have o3z (T : FS) (α : Fin dS) : contract (raw T) α = qS T α :=
    vOE qS T α
  have vOF (z : V) (i : Fin n) (α : Fin dS) :
      contract (principal (t, z) i) α =
        ∑ d, ai F.metric (t, z) i d *
          fderiv ℝ (fun y => fS α (t, y)) z (e d) := by
    apply vOG
      (fun l j k m => qS (B l j k m) α)
      (fun β => raw (qS.symm (EuclideanSpace.single β 1))) α
    intro β
    change contract (raw (qS.symm (EuclideanSpace.single β 1))) α = _
    rw [o3z, ContinuousLinearEquiv.apply_symm_apply]
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have o3A (i l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => principal (t, z) i l j k m) c.target := by
    have lC : ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : V => (t, c.symm z)) c.target :=
      contMDiffOn_const.prodMk (contMDiffOn_chart_symm (x := x0))
    have hinv : ContDiffOn ℝ ∞ (fun z => (G F.metric (t, z)).inverse) c.target := by
      simpa only [G, eH, FH, BH, V, hom_trivializationAt_apply, Function.comp_def] using
        ((bI5 F.smooth x0).2.2.comp lC
          (fun z hz => ⟨interior_subset htF, hbase z hz⟩)).contDiffOn
    apply ContDiffOn.sum
    intro d _
    exact ((EuclideanSpace.proj i).contDiff.comp_contDiffOn
      (hinv.clm_apply contDiffOn_const)).mul
      (ContDiffOn.sum (fun β _ => contDiffOn_const.mul
        (((hfS β).fderiv_of_isOpen c.open_target (by simp)).clm_apply contDiffOn_const)))
  have htJ : t ∈ J ∩ J' := interior_subset ht
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from inter_subset_right) subset_rfl)
  have lC : ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : V => (t, c.symm z)) c.target :=
    contMDiffOn_const.prodMk (contMDiffOn_chart_symm (x := x0))
  have o3B (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) :
      ContDiffOn ℝ ∞ (fun z => G g (t, z)) c.target := by
    simpa only [G, eH, FH, BH, V, hom_trivializationAt_apply, Function.comp_def] using
      ((bI5 hg x0).2.1.comp lC
        (fun z hz => ⟨htJ, hbase z hz⟩)).contDiffOn
  have hginv (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) :
      ContDiffOn ℝ ∞ (fun z => (G g (t, z)).inverse) c.target := by
    simpa only [G, eH, FH, BH, V, hom_trivializationAt_apply, Function.comp_def] using
      ((bI5 hg x0).2.2.comp lC
        (fun z hz => ⟨htJ, hbase z hz⟩)).contDiffOn
  have hai (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) (i d : Fin n) :
      ContDiffOn ℝ ∞ (fun z => ai g (t, z) i d) c.target := by
    simpa only [ai, Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        ((hginv g hg).clm_apply (contDiffOn_const (c := EuclideanSpace.proj d)))
  have kN (g : ℝ → RiemannianMetric n M)
      (D : (r : ℝ) → aO (g r))
      (hg : RiemannianMetric.ahF g (J ∩ J')) (i j l : Fin n) :
      ContDiffOn ℝ ∞ (fun z => gamma g D (t, z) i j l) c.target := by
    have hs := contMDiffOn_connection_family_apply hg D eT.open_baseSet
      (frame j) (frame i) (iki j) (iki i)
    have hmaps : MapsTo (fun p : ℝ × M => TotalSpace.mk' V p.2
        ((D p.1).connection (frame j) p.2 (frame i p.2)))
        ((J ∩ J') ×ˢ eT.baseSet) eT.source :=
      fun p hp => eT.mem_source.mpr hp.2
    have hc := (eT.contMDiffOn_iff hmaps).mp hs
    have hh : ContDiffOn ℝ ∞ (fun z : V => eT.continuousLinearMapAt ℝ (c.symm z)
        ((D t).connection (frame j) (c.symm z) (frame i (c.symm z)))) c.target := by
      apply ((hc.2.comp lC (fun z hz => ⟨htJ, hbase z hz⟩)).contDiffOn).congr
      intro z hz
      exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ eT (hbase z hz) _
    exact (EuclideanSpace.proj l).contDiff.comp_contDiffOn hh
  have vOH : ContDiffOn ℝ ∞ (fun z => aZz (t, z)) c.target := by
    apply ((o3B F.metric hF).sub (o3B F'.metric hF')).congr
    intro z hz
    exact gAX t z hz
  have o3C (i j l : Fin n) :
      ContDiffOn ℝ ∞ (fun z => ag (bI4 (t, z)) i j l) c.target := by
    apply ((kN F.metric F.connection hF i j l).sub
      (kN F'.metric F'.connection hF' i j l)).congr
    intro z hz
    exact hag t z hz i j l
  have vOI : ContDiffOn ℝ ∞ (fun z => bAI (t, z)) c.target := by
    apply (lyJ.sub lyK).congr
    intro z hz
    exact hSsub t z hz
  have vOJ (T : V → FS) (hT : ContDiffOn ℝ ∞ T c.target) (l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => raw (T z) l j k m) c.target := by
    simpa only [raw, Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn
        (((hT.clm_apply (contDiffOn_const (c := e j))).clm_apply
          (contDiffOn_const (c := e k))).clm_apply (contDiffOn_const (c := e m)))
  have hact (g : V → Fin n → Fin n → Fin n → ℝ)
      (T : V → Fin n → Fin n → Fin n → Fin n → ℝ)
      (hg : ∀ i j l, ContDiffOn ℝ ∞ (fun z => g z i j l) c.target)
      (hT : ∀ l j k m, ContDiffOn ℝ ∞ (fun z => T z l j k m) c.target) (d l j k m) :
      ContDiffOn ℝ ∞ (fun z => act (g z) (T z) d l j k m) c.target :=
    ContDiffOn.sum (fun p _ =>
      ((((hg d p l).mul (hT p j k m)).sub ((hg d j p).mul (hT l p k m))).sub
        ((hg d k p).mul (hT l j p m))).sub ((hg d m p).mul (hT l j k p)))
  have hkp (d l j k m : Fin n) : ContDiffOn ℝ ∞ (fun z => kp (t, z) d l j k m) c.target :=
    (((jGX l j k m).fderiv_of_isOpen c.open_target (by simp)).clm_apply
      contDiffOn_const).add
      (hact _ _ (kN F'.metric F'.connection hF') jGX d l j k m)
  have hvp (i l j k m : Fin n) : ContDiffOn ℝ ∞ (fun z => vp (t, z) i l j k m) c.target :=
    ContDiffOn.sum (fun d _ => (hai F'.metric hF' i d).mul (hkp d l j k m))
  have lyM (i l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => w (t, z) i l j k m) c.target := by
    apply ContDiffOn.sum
    intro d _
    exact (((hai F.metric hF i d).mul
      (hact _ _ (kN F.metric F.connection hF) (vOJ _ vOI) d l j k m)).add
      (((EuclideanSpace.proj i).contDiff.comp_contDiffOn
        ((hginv F.metric hF).clm_apply (vOH.clm_apply
          ((hginv F'.metric hF').clm_apply contDiffOn_const)))).neg.mul
            (hkp d l j k m))).add
      ((hai F.metric hF i d).mul (hact _ _ o3C jGX d l j k m))
  have hdiv (g : V → Fin n → Fin n → Fin n → ℝ)
      (T : V → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
      (hg : ∀ i j l, ContDiffOn ℝ ∞ (fun z => g z i j l) c.target)
      (hT : ∀ i l j k m, ContDiffOn ℝ ∞ (fun z => T z i l j k m) c.target) (l j k m) :
      ContDiffOn ℝ ∞ (fun z => div (g z) (T z) l j k m) c.target :=
    ContDiffOn.sum (fun i _ => (hact _ _ hg (hT i) i l j k m).add
      (ContDiffOn.sum (fun p _ => (hg i p i).mul (hT p l j k m))))
  have ate (T : V → Fin n → Fin n → Fin n → Fin n → ℝ)
      (hT : ∀ l j k m, ContDiffOn ℝ ∞ (fun z => T z l j k m) c.target) (α : Fin dS) :
      ContDiffOn ℝ ∞ (fun z => contract (T z) α) c.target :=
    ContDiffOn.sum (fun l _ => ContDiffOn.sum (fun j _ => ContDiffOn.sum (fun k _ =>
      ContDiffOn.sum (fun m _ => contDiffOn_const.mul (hT l j k m)))))
  have hW (α : Fin dS) : ContDiffOn ℝ ∞ (fun z => W (t, z) α) c.target :=
    ate _ (fun l j k m =>
      (hdiv _ _ (kN F.metric F.connection hF)
        (fun i l j k m => (o3A i l j k m).add (lyM i l j k m)) l j k m).add
      (hdiv _ _ o3C hvp l j k m)) α
  have awc (T : V → FS) (hT : ContDiffOn ℝ ∞ T c.target)
      (a b : V → V) (ha : ContDiffOn ℝ ∞ a c.target) (hb : ContDiffOn ℝ ∞ b c.target) :
      ContDiffOn ℝ ∞ (fun z => ric (T z) (a z) (b z)) c.target := by
    apply ContDiffOn.sum
    intro k _
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
        (((hT.clm_apply (contDiffOn_const (c := e k))).clm_apply ha).clm_apply hb)
  have aQ9 (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J'))
      (T : V → FS) (hT : ContDiffOn ℝ ∞ T c.target) (l j k m : Fin n) :
      ContDiffOn ℝ ∞ (fun z => a6G (G g (t, z)).inverse (T z) l j k m) c.target := by
    dsimp only [a6G]
    change ContDiffOn ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) l) ∘ _) c.target
    apply (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro d _
    apply (hai g hg i d).smul
    have hev (a b r : Fin n) : ContDiffOn ℝ ∞ (fun z => T z (e a) (e b) (e r)) c.target :=
      ((hT.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have h1 := ((hT.clm_apply (hev j k i)).clm_apply (contDiffOn_const (c := e d))).clm_apply
      (contDiffOn_const (c := e m))
    have h2 := (contDiffOn_const (c := (2 : ℝ))).smul
      (((hT.clm_apply (contDiffOn_const (c := e k))).clm_apply
        (contDiffOn_const (c := e i))).clm_apply (hev d j m))
    have h3 := (contDiffOn_const (c := (2 : ℝ))).smul
      (((hT.clm_apply (contDiffOn_const (c := e i))).clm_apply
        (contDiffOn_const (c := e j))).clm_apply (hev k d m))
    have h4 := (awc _ hT _ _ (hev j k m) (contDiffOn_const (c := e i))).smul
      (contDiffOn_const (c := e d))
    have h5 := (awc _ hT _ _ (contDiffOn_const (c := e j))
      (contDiffOn_const (c := e i))).smul (hev d k m)
    have h6 := (awc _ hT _ _ (contDiffOn_const (c := e k))
      (contDiffOn_const (c := e i))).smul (hev j d m)
    have h7 := (awc _ hT _ _ (contDiffOn_const (c := e m))
      (contDiffOn_const (c := e i))).smul (hev j k d)
    exact (((((h1.sub h2).add h3).add h4).sub h5).sub h6).sub h7
  have hQ (α : Fin dS) : ContDiffOn ℝ ∞ (fun z => fQ3 (t, z) α) c.target :=
    ate _ (fun l j k m => (aQ9 F.metric hF _ lyJ l j k m).sub
      (aQ9 F'.metric hF' _ lyK l j k m)) α
  have o3D :
      (∀ α i, ContDiffOn ℝ 1 (fun z => U (t, z) α i) c.target) ∧
      (∀ α, ContinuousOn (fun z => W (t, z) α + fQ3 (t, z) α) c.target) := by
    exact ⟨fun α i => (ate _ (lyM i) α).of_le (by simp),
      fun α => ((hW α).add (hQ α)).continuousOn⟩
  refine ⟨o3D.1, o3D.2, ?_⟩
  intro α z hz
  let rp := fun l j k m => ∑ i,
    fderiv ℝ (fun y => principal (t, y) i l j k m) z (e i)
  let ru := fun l j k m => ∑ i,
    fderiv ℝ (fun y => w (t, y) i l j k m) z (e i)
  let low := fun l j k m =>
    div (gamma F.metric F.connection (t, z)) (principal (t, z) + w (t, z)) l j k m +
      div (ag (bI4 (t, z))) (vp (t, z)) l j k m +
      a6G (G F.metric (t, z)).inverse (bfS (t, z)) l j k m -
      a6G (G F'.metric (t, z)).inverse (aPU (t, z)) l j k m
  have htime : HasDerivAt (fun s => fS α (s, z)) (contract (rp + ru + low) α) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
          HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
            (vOA z hz l j k m).const_mul (qS (B l j k m) α)))))
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun s => (o3z (bAI (s, z)) α).symm))
  have hdiff : fderiv ℝ (fS α) (t, z) (1, 0) = contract (rp + ru + low) α := by
    have hf := ((dSu α).contDiffAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) (c.open_target.mem_nhds hz))).differentiableAt
        (by simp)
    have aak : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hc : HasDerivAt (fun s => fS α (s, z))
        (fderiv ℝ (fS α) (t, z) (1, 0)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
        hf.hasFDerivAt.comp_hasDerivAt t aak
    exact hc.unique htime
  have jrd : contract rp α =
      ∑ i, fderiv ℝ (fun y => ∑ d, ai F.metric (t, y) i d *
        fderiv ℝ (fun z => fS α (t, z)) y (e d)) z (e i) := by
    have hh := o3E
      (fun l j k m => qS (B l j k m) α)
      (fun i l j k m y => principal (t, y) i l j k m) z
      (fun i l j k m => ((o3A i l j k m).contDiffAt
        (c.open_target.mem_nhds hz)).differentiableAt (by simp))
    change contract rp α = ∑ i,
      fderiv ℝ (fun y => contract (principal (t, y) i) α) z (e i) at hh
    simpa only [vOF] using hh
  have vOK : contract ru α =
      ∑ i, fderiv ℝ (fun y => U (t, y) α i) z (e i) := by
    exact o3E
      (fun l j k m => qS (B l j k m) α)
      (fun i l j k m y => w (t, y) i l j k m) z
      (fun i l j k m => ((lyM i l j k m).contDiffAt
        (c.open_target.mem_nhds hz)).differentiableAt (by simp))
  have lyN : contract low α = W (t, z) α + fQ3 (t, z) α := by
    dsimp only [low, W, fQ3, contract]
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hadd (a b : Fin n → Fin n → Fin n → Fin n → ℝ) :
      contract (a + b) α = contract a α + contract b α := by
    simp only [contract, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hdiff, hadd, hadd, jrd, vOK, lyN]
end lyI
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem il6 (g : RiemannianMetric n M)
    (p : M) (i j : Fin n) :
    Qj ℝ ∞ (fun z => bTv g p z i j)
      (extChartAt (𝓡 n) p).target := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hpair : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (oX p i y) (oX p j y))
      (chartAt E p).source :=
    (aXO p i).inner_bundle (aXO p j)
  have hcomp := hpair.comp (contMDiffOn_extChartAt_symm p)
    (fun z hz => show (extChartAt (𝓡 n) p).symm z ∈ (chartAt E p).source from
      by simpa only [extChartAt_source] using (extChartAt (𝓡 n) p).map_target hz)
  exact hcomp.contDiffOn
theorem lBo (g : RiemannianMetric n M)
    (p : M) {z : E} (hz : z ∈ (extChartAt (𝓡 n) p).target) :
    (bTv g p z).PosDef := by
  have hy : (extChartAt (𝓡 n) p).symm z ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) p).map_target hz
  exact euQ g (oX p) _ (boQ p _ hy)
    (bMh p _ hy)
end PoincareMT.anS
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
section LinearAlgebra
variable {E : Type*} [Qd E] [Qk ℝ E]
local instance afqZ : Qd (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afq0 : Qk ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afq1 : Qd (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afq2 : Qk ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afq3 :
    Qd (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance afq4 :
    Qk ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance afq5 : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afq6 : Qk ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afq7 : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afq8 : Qk ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def iEY (Γ : E →L[ℝ] E →L[ℝ] E)
    (DΓ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (A : E) : E →L[ℝ] E :=
  (DΓ.flip A).flip A - (DΓ A).flip A + Γ.flip (Γ A A) - (Γ A).comp (Γ.flip A)
theorem lv6 (Γ : E →L[ℝ] E →L[ℝ] E)
    (DΓ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (A y : E) :
    iEY Γ DΓ A y =
      DΓ y A A - DΓ A y A + Γ y (Γ A A) - Γ A (Γ y A) := rfl
def j2q (Γ : E →L[ℝ] E →L[ℝ] E)
    (D : E →L[ℝ] ℝ) (D₂ : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  D₂ - ((ContinuousLinearMap.compL ℝ E E ℝ) D).comp Γ
theorem qcT (Γ : E →L[ℝ] E →L[ℝ] E)
    (D : E →L[ℝ] ℝ) (D₂ : E →L[ℝ] E →L[ℝ] ℝ) (y w : E) :
    j2q Γ D D₂ y w = D₂ y w - D (Γ y w) := rfl
def gzX (G : E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (DΓ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] ℝ)
    (D₂ : E →L[ℝ] E →L[ℝ] ℝ) (A : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -(G.comp (iEY Γ DΓ A)) + j2q Γ D D₂ -
    ((ContinuousLinearMap.compL ℝ E E ℝ) (G.flip A)).comp B
theorem jFU (G : E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E) (DΓ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] ℝ)
    (D₂ : E →L[ℝ] E →L[ℝ] ℝ) (A y w : E) :
    gzX G Γ DΓ B D D₂ A y w =
      -G (iEY Γ DΓ A y) w +
        (D₂ y w - D (Γ y w)) - G (B y w) A := rfl
set_option maxHeartbeats 1200000 in
theorem yZC [FiniteDimensional ℝ E]
    {X : Type*} [Qd X] [Qk ℝ X] {S : Set X}
    (G : X → E →L[ℝ] E →L[ℝ] ℝ) (Γ : X → E →L[ℝ] E →L[ℝ] E)
    (DΓ : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (B : X → E →L[ℝ] E →L[ℝ] E) (D : X → E →L[ℝ] ℝ)
    (D₂ : X → E →L[ℝ] E →L[ℝ] ℝ) (A : X → E)
    (hG : Qj ℝ ∞ G S) (hΓ : Qj ℝ ∞ Γ S)
    (hDΓ : Qj ℝ ∞ DΓ S) (hB : Qj ℝ ∞ B S)
    (hD : Qj ℝ ∞ D S) (hD₂ : Qj ℝ ∞ D₂ S)
    (hA : Qj ℝ ∞ A S) :
    Qj ℝ ∞ (fun z ↦ gzX (G z) (Γ z) (DΓ z)
      (B z) (D z) (D₂ z) (A z)) S := by
  apply contDiffOn_clm_apply.mpr
  intro y
  apply contDiffOn_clm_apply.mpr
  intro w
  simp only [jFU]
  have hy : Qj ℝ ∞ (fun _ : X ↦ y) S := contDiffOn_const
  have hw : Qj ℝ ∞ (fun _ : X ↦ w) S := contDiffOn_const
  have hR : Qj ℝ ∞ (fun z ↦ iEY (Γ z) (DΓ z) (A z) y) S :=
    ((((hDΓ.clm_apply hy).clm_apply hA).clm_apply hA).sub
      (((hDΓ.clm_apply hA).clm_apply hy).clm_apply hA)).add
      ((hΓ.clm_apply hy).clm_apply ((hΓ.clm_apply hA).clm_apply hA)) |>.sub
      ((hΓ.clm_apply hA).clm_apply ((hΓ.clm_apply hy).clm_apply hA))
  exact (((hG.clm_apply hR).clm_apply hw).neg.add
    (((hD₂.clm_apply hy).clm_apply hw).sub
      (hD.clm_apply ((hΓ.clm_apply hy).clm_apply hw)))).sub
    ((hG.clm_apply ((hB.clm_apply hy).clm_apply hw)).clm_apply hA)
end LinearAlgebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local instance afq9 : Qd (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afra : Qk ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afrb :
    Qd (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrc :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afrd :
    Qd (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afre :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance afrf :
    Qd (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedAddCommGroup
local instance afrg :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedSpace
local instance weightedJacobiTrilinGroup :
    Qd (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance afrh :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance afri :
    Qd (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrj :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
def dow {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (z : ℝ × Qa ℝ (Fin n)) :
    (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] Qa ℝ (Fin n) :=
  (Ring.inverse (aGl F T x z)).comp
    (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem jFe {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target)
    (η : Qa ℝ (Fin n) →L[ℝ] ℝ) (w : Qa ℝ (Fin n)) :
    ac9 F T x z (dow F T x z η) w = η w :=
  qb2 F T x hz η w
theorem fQh {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target) (v : Qa ℝ (Fin n)) :
    dow F T x z (ac9 F T x z v) = v := by
  change Ring.inverse (aGl F T x z) (aGl F T x z v) = v
  exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) ↦ A v)
    (Ring.inverse_mul_cancel _ (dbL F T x hz))
theorem jFf {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Qj ℝ ∞ (dow F T x)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
  (j1K F T x htime).clm_comp contDiffOn_const
def aEa {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ) (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  yZn (dow F T x z)
    (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) z)
theorem fQf {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ) (z : ℝ × Qa ℝ (Fin n))
    (v w : Qa ℝ (Fin n)) :
    aEa F T x C z v w = aVN F T x C z v w := rfl
set_option maxHeartbeats 2000000 in
theorem d88 {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Qj ℝ ∞ (aEa F T x C)
      (C ×ˢ (extChartAt (𝓡 n) x).target) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  change ContDiffOn ℝ ∞ (fun z ↦ aVN F T x C z v w)
    (C ×ˢ (extChartAt (𝓡 n) x).target)
  let k : ℝ × Qa ℝ (Fin n) →
      (ℝ × Qa ℝ (Fin n)) ×
        (Qa ℝ (Fin n) × Qa ℝ (Fin n)) := fun z ↦ (z, (v, w))
  have hk : Qn ℝ ∞ k := contDiff_id.prodMk contDiff_const
  have hm : MapsTo k (C ×ˢ (extChartAt (𝓡 n) x).target)
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) := fun z hz ↦ ⟨hz, mem_univ (v, w)⟩
  have h := ContDiffOn.comp (gMh F T x hC htime)
    hk.contDiffOn hm
  exact h
theorem qbU {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {s : ℝ} (hs : s ∈ C) {q : Qa ℝ (Fin n)}
    (hq : q ∈ (extChartAt (𝓡 n) x).target) (v w : Qa ℝ (Fin n)) :
    aYK C (extChartAt (𝓡 n) x).target (aEa F T x C) (s, q) v w =
      aYK C (extChartAt (𝓡 n) x).target
        (fun z ↦ aVN F T x C z v w) (s, q) := by
  have hΓ := d88 F T x hC htime
  have h := ((dzp _ hΓ hs hq).clm_apply
    (hasDerivWithinAt_const s C v)).clm_apply (hasDerivWithinAt_const s C w)
  have yZD := (gMh F T x hC htime).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun z hz ↦ ⟨hz, mem_univ (v, w)⟩)
  have h' := dzp _ yZD hs hq
  have heq := (h.derivWithin (hC s hs)).symm.trans (h'.derivWithin (hC s hs))
  simpa only [map_zero, add_zero, add_apply, Function.comp_def, id_eq] using heq
theorem j1X {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {s : ℝ} (hs : s ∈ C) {q : Qa ℝ (Fin n)}
    (hq : q ∈ (extChartAt (𝓡 n) x).target) (v w z : Qa ℝ (Fin n)) :
    auF C (extChartAt (𝓡 n) x).target
        (aEa F T x C) (s, q) v w z =
      fderiv ℝ (fun r ↦ aVN F T x C (s, r) w z) q v := by
  have hd := bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (d88 F T x hC htime) hs hq
  have heq := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) ↦ A v)
    (((hd.clm_apply (hasFDerivAt_const w q)).clm_apply (hasFDerivAt_const z q)).fderiv)
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero, fQf] using heq.symm
def cgI {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ) (z : ℝ × Qa ℝ (Fin n))
    (A : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  gzX (ac9 F T x z) (aEa F T x C z)
    (auF C (extChartAt (𝓡 n) x).target (aEa F T x C) z)
    (aYK C (extChartAt (𝓡 n) x).target (aEa F T x C) z)
    (auF C (extChartAt (𝓡 n) x).target (ay9 F T x) z)
    (auF C (extChartAt (𝓡 n) x).target
      (auF C (extChartAt (𝓡 n) x).target (ay9 F T x)) z) A
set_option maxHeartbeats 1200000 in
theorem jFx {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M)
    (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Qj ℝ ∞
      (fun z : (ℝ × Qa ℝ (Fin n)) × Qa ℝ (Fin n) ↦
        cgI F T x C z.1 z.2)
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) := by
  let U := (extChartAt (𝓡 n) x).target
  let Ω := (C ×ˢ U) ×ˢ (univ : Set (Qa ℝ (Fin n)))
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hmap : MapsTo (Prod.fst : (ℝ × Qa ℝ (Fin n)) ×
      Qa ℝ (Fin n) → ℝ × Qa ℝ (Fin n)) Ω (C ×ˢ U) := fun z hz ↦ hz.1
  have hG := (btE F T x htime).comp contDiffOn_fst hmap
  have hΓ₀ := d88 F T x hC htime
  have hΓ := hΓ₀.comp contDiffOn_fst hmap
  have hDΓ := (btF hC hU _ hΓ₀).comp contDiffOn_fst hmap
  have hB := (dOY hC hU _ hΓ₀).comp contDiffOn_fst hmap
  have hD₀ := btF hC hU _
    (cRW F jo T x htime)
  have hD := hD₀.comp contDiffOn_fst hmap
  have hD₂ := (btF hC hU _ hD₀).comp contDiffOn_fst hmap
  exact yZC _ _ _ _ _ _ _ hG hΓ hDΓ hB hD hD₂ contDiffOn_snd
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
theorem iEd (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    oX x (aue (aDu V x) z) (V.wJ z.1 z.2) =
      jV (n := n) (fun r ↦ V.wJ r z.2) z.1 := by
  have hq := (((cCX V x) z hz).contDiffAt
    ((cn5 V x).mem_nhds hz)).differentiableAt (by simp)
  have hd := (bkj (aDu V x) hq).deriv
  have hα := (((V.azM z hz.1).contMDiffAt
    (V.aKW.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  change deriv ((extChartAt (𝓡 n) x) ∘ (fun r ↦ V.wJ r z.2)) z.1 =
    aue (aDu V x) z at hd
  rw [← hd]
  exact deD hz.2 hα
theorem miH (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    oX x (apJ (aDu V x) z) (V.wJ z.1 z.2) =
      jV (n := n) (V.wJ z.1) z.2 := by
  have hq := (((cCX V x) z hz).contDiffAt
    ((cn5 V x).mem_nhds hz)).differentiableAt (by simp)
  have hd := (bCn (aDu V x) hq).deriv
  have hα := (((V.azM z hz.1).contMDiffAt
    (V.aKW.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  change deriv ((extChartAt (𝓡 n) x) ∘ V.wJ z.1) z.2 =
    apJ (aDu V x) z at hd
  rw [← hd]
  exact deD hz.2 hα
theorem eXg (V : aqx F T τ₁ τ₂ p)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    Qs (𝓘(ℝ, ℝ)) (𝓡 n) V.ac1 s := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  exact miI (qbG V hzero) hs
theorem eXe (V : aqx F T τ₁ τ₂ p)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    oX x (aue (aDu V x) (s, 0)) (V.ac1 s) =
      acy (n := n) V.ac1 (abF τ₁ τ₂) s := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have h := iEd V (x := x) (z := (s, 0))
    ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  unfold acy
  dsimp only [abF]
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs).uniqueMDiffWithinAt)
    (eXg V hs)]
  exact h
theorem gMd (V : aqx F T τ₁ τ₂ p)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    oX x (apJ (aDu V x) (s, 0)) (V.ac1 s) =
      atq V s := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  exact miH V ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
set_option maxHeartbeats 1500000 in
theorem iEy (V : aqx F T τ₁ τ₂ p)
    (x : M) (W : ℝ × ℝ → Qa ℝ (Fin n))
    (hW : Qj ℝ ∞ W (bUq V x))
    (Y : ∀ s, Qb (𝓡 n) (V.ac1 s))
    (aaL : ∀ s ∈ abF τ₁ τ₂,
      V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source →
      oX x (W (s, 0)) (V.ac1 s) = Y s)
    (E : agB (abF τ₁ τ₂) V.ac1 Y)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1 Y
        (abF τ₁ τ₂) E s =
      oX x (aue W (s, 0) +
        aVN F T x (abF τ₁ τ₂)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0)) (W (s, 0))) (V.ac1 s) := by
  let C := abF τ₁ τ₂
  let Ω := bUq V x
  let N := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let c := fun r : ℝ ↦ W (r, 0)
  have hΩ : IsOpen Ω := cn5 V x
  have hN : IsOpen N := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hsN : s ∈ N := ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  have hc : Qj ℝ ∞ c N :=
    hW.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr ↦ hr)
  have hsrc : MapsTo V.ac1 (C ∩ N)
      (chartAt (Qa ℝ (Fin n)) x).source := fun r hr ↦ hr.2.2
  have azW (r : ℝ) (hr : r ∈ C ∩ N) :
      oX x (c r) (V.ac1 r) = Y r := aaL r hr.1 (hsrc hr)
  have hpb := eXf F (fun r ↦ T - r ^ 2)
    hN x V.ac1 c hc hsrc Y azW E hs hsN
      (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs)
      (eXg V hs)
  have hdc := (bkj W
    (((hW (s, 0) hsN).contDiffAt (hΩ.mem_nhds hsN)).differentiableAt (by simp))).deriv
  have hdq := (bkj (aDu V x)
    ((((cCX V x) (s, 0) hsN).contDiffAt
      (hΩ.mem_nhds hsN)).differentiableAt (by simp))).deriv
  change deriv c s = aue W (s, 0) at hdc
  change deriv ((extChartAt (𝓡 n) x) ∘ V.ac1) s =
    aue (aDu V x) (s, 0) at hdq
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J :=
    p.agF _ (deC p hr)
  rw [hpb, hdc, hdq, doz F T htime hx hs]
  exact ((trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) x).symmL ℝ (V.ac1 s)).map_add _ _ |>.symm
theorem mh2 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1
        (atq V) (abF τ₁ τ₂) D.aD9 s =
      oX x (aue (apJ (aDu V x)) (s, 0) +
        aVN F T x (abF τ₁ τ₂)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0))
          (apJ (aDu V x) (s, 0))) (V.ac1 s) :=
  iEy V x _
    (b5a (cn5 V x) _ (cCX V x))
    _ (fun r hr hx ↦ gMd V hr hx) D.aD9 hs hx
theorem mh4 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1
        (acy (n := n) V.ac1 (abF τ₁ τ₂))
        (abF τ₁ τ₂) D.aNZ s =
      oX x (aue (aue (aDu V x)) (s, 0) +
        aVN F T x (abF τ₁ τ₂)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0))
          (aue (aDu V x) (s, 0))) (V.ac1 s) :=
  iEy V x _
    (b48 (cn5 V x) _ (cCX V x))
    _ (fun r hr hx ↦ eXe V hr hx) D.aNZ hs hx
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [ConnectedSpace M] [T3Space M] [Qr M] [Qt M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y4r
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    deI G τ x = (2 * Real.sqrt τ) ^ n := by
  have a7E : (fun i j : Fin n ↦
      axQ (F.metric (T - τ)) (aym G τ) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      (4 * τ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [mj4 hL akk G hmax hT ko
      acn hb hbmax heq x _ _ hτ hτb]
    change 4 * τ * inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j) = (4 * τ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    simp only [OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
  change Real.sqrt (Matrix.det _) = _
  rw [a7E]
  exact y3R n hτ.le
theorem y4s
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    G.toapa.action (apY (F.metric T) p x) τ /
      (2 * Real.sqrt τ) = ‖x‖ ^ 2 := by
  let a := G.toapa.action (apY (F.metric T) p x) τ /
    (2 * Real.sqrt τ)
  have hw := congrFun (mj5 hL
    akk G hmax hT ko acn hτ (hτb.trans hbmax)
    (gMB hL akk G hmax hT ko acn
      hb hbmax hτ hτb.le heq)) x
  change Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-a) *
    deI G τ x = (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2) at hw
  rw [y4r hL akk G hmax hT ko
    acn hb hbmax heq x hτ hτb] at hw
  have he : (2 : ℝ) ^ n * Real.exp (-a) = (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2) := by
    calc
      _ = (Real.rpow τ (-(n : ℝ) / 2) * (2 * Real.sqrt τ) ^ n) * Real.exp (-a) := by
        rw [y3S n hτ]
      _ = _ := by nlinarith only [hw]
  have h := Real.exp_injective (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)) he)
  exact neg_injective h
end PoincareMT.abG
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} (D : aO g) {f : M → ℝ}
  (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
  {γ : ℝ → M} (hγ : IsMIntegralCurve γ (D.cih f))
include hf hγ
theorem mmS (t : ℝ) :
    Qu (f ∘ γ)
      (g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t)) /
        dV2
          (g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t)))) t := by
  have hcomp := (((hf (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hγ t)).hasFDerivAt.hasDerivAt
  convert! hcomp using 1
  change _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t)
    ((1 : ℝ) • D.cih f (γ t))
  rw [one_smul, cih, map_smul]
  change _ = _ * mvfderiv (𝓡 n) f (γ t) (D.gradient f (γ t))
  rw [← D.aha]
  ring
theorem qiQ (t : ℝ) :
    0 ≤ deriv (f ∘ γ) t ∧ deriv (f ∘ γ) t ≤ 1 := by
  rw [(D.mmS hf hγ t).deriv]
  let q := g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t))
  have hq : 0 ≤ q := by
    by_cases hz : D.gradient f (γ t) = 0
    · simp [q, hz]
    · exact (g.pos _ _ hz).le
  have hd : 0 < dV2 q :=
    lt_of_lt_of_le (by norm_num) (j32 q)
  exact ⟨div_nonneg hq hd.le,
    (div_le_one hd).mpr (mmR q)⟩
theorem zgu :
    Monotone (f ∘ γ) ∧ Antitone (fun t => f (γ t) - t) := by
  have hd := D.mmS hf hγ
  refine ⟨monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (D.qiQ hf hγ t).1), ?_⟩
  apply antitone_of_deriv_nonpos
    (fun t => ((hd t).sub (hasDerivAt_id t)).differentiableAt)
  intro t
  rw [((hd t).sub (hasDerivAt_id t)).deriv]
  have h := (D.qiQ hf hγ t).2
  rw [(hd t).deriv] at h
  linarith
theorem j3Z {a : ℝ}
    (ha : ∀ x, a < f x → 1 ≤ g.inner x (D.gradient f x) (D.gradient f x))
    (hstart : a < f (γ 0)) {t : ℝ} (ht : a < f (γ 0) + t) :
    f (γ t) = f (γ 0) + t := by
  obtain ⟨hmono, hanti⟩ := D.zgu hf hγ
  have tW (r : ℝ) (hr : r ∈ Ioi (a - f (γ 0))) : a < f (γ r) := by
    by_cases hr0 : 0 ≤ r
    · exact hstart.trans_le (hmono hr0)
    · have h := hanti (le_of_not_ge hr0)
      dsimp only at h
      change a - f (γ 0) < r at hr
      linarith
  have hd (r : ℝ) (hr : r ∈ Ioi (a - f (γ 0))) :
      Qu (fun s => f (γ s) - s) 0 r := by
    have h := D.mmS hf hγ r
    have hq := ha (γ r) (tW r hr)
    rw [mmQ hq, div_self (by linarith :
      g.inner (γ r) (D.gradient f (γ r)) (D.gradient f (γ r)) ≠ 0)] at h
    convert! h.sub (hasDerivAt_id r) using 1 <;> simp
  have heq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv)
    (show t ∈ Ioi (a - f (γ 0)) by change a - f (γ 0) < t; linarith)
    (show (0 : ℝ) ∈ Ioi (a - f (γ 0)) by change a - f (γ 0) < 0; linarith)
  linarith
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def cgN (g : RiemannianMetric n M) (p : M) :=
  g.c7 (extChartAt (𝓡 n) p).symm
def lyh (g : RiemannianMetric n M) (p : M)
    (y : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
  ∑ i, abq.aaZ (cgN g p) y
    (EuclideanSpace.basisFun (Fin n) ℝ i)
    ((cgN g p y).inverse (EuclideanSpace.proj i))
def fQW (g : RiemannianMetric n M) (p : M)
    (f : Qa ℝ (Fin n) → ℝ) (y : Qa ℝ (Fin n)) : ℝ :=
  (∑ i, fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.basisFun (Fin n) ℝ i)
    ((cgN g p y).inverse (EuclideanSpace.proj i))) -
      fderiv ℝ f y (lyh g p y)
theorem vL6 {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} (p : M) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) p).target)
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ((extChartAt (𝓡 n) p).symm y)) :
    D.laplacian f ((extChartAt (𝓡 n) p).symm y) =
      fQW g p (f ∘ (extChartAt (𝓡 n) p).symm) y := by
  let c := extChartAt (𝓡 n) p
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ c.target) :
      Qo (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hi (x : Qa ℝ (Fin n)) (hx : x ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hx
  obtain ⟨gE, DE, V, hVo, hyV, _, hE⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target p) hy
      (g.c7 c.symm) (g.apf p)
      (fun x _ v w => g.symm _ _ _)
      (fun x hx v hv => by
        apply g.pos (c.symm x)
        intro hz
        apply hv
        apply (hi x hx).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 y] cgN g p := by
    filter_upwards [hVo.mem_nhds hyV] with x hx
    exact hE x hx
  have hinv : ∀ᶠ x in 𝓝 y, (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hy) hi
  have d7 : ∀ᶠ x in 𝓝 y, ∀ v w : Qa ℝ (Fin n),
      gE.inner x v w = g.inner (c.symm x)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x v)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x w) := by
    filter_upwards [heq] with x hx v w
    exact congrArg (fun B => B v w) hx
  have hΓ : abq.aaZ gE.jd y =
      abq.aaZ (cgN g p) y := by
    simp only [abq.aaZ, heq.self_of_nhds, heq.fderiv_eq]
  rw [← DE.b89 D (hc y hy) hinv d7 hf,
    DE.ens
      (contMDiffAt_iff_contDiffAt.mp (hf.comp y (hc y hy))), hΓ]
  change (∑ i, fderiv ℝ (fderiv ℝ (f ∘ c.symm)) y
    (EuclideanSpace.basisFun (Fin n) ℝ i)
    ((gE.jd y).inverse (EuclideanSpace.proj i))) -
      fderiv ℝ (f ∘ c.symm) y (∑ i,
        abq.aaZ (cgN g p) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          ((gE.jd y).inverse (EuclideanSpace.proj i))) = _
  rw [heq.self_of_nhds]
  rfl
theorem vL7 (g : RiemannianMetric n M) (p : M)
    {f h : Qa ℝ (Fin n) → ℝ} {y : Qa ℝ (Fin n)}
    (he : f =ᶠ[𝓝 y] h) : fQW g p f y = fQW g p h y := by
  unfold fQW
  rw [he.fderiv_eq, he.fderiv.fderiv_eq]
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def x7Z
    (G38 : pUl.{u})
    {g₀ : k5}
    {M : Type u} [Qc M] [Qr M]
    [Qt M] [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (N : aPs (M := M))
    (D : b5S N)
    (F : ayb.{u} g₀)
    (hF : F.flow = D.certificate.flow)
    (W : aFb F.flow) : Prop :=
  ∃ A : aKf.{u},
    let l8 := Classical.choose (G38.topology A)
    let izX := Classical.choose_spec (G38.topology A)
    ∃ cQ : anJ * F.flow.parameters.epsilon ≤ l8,
      ∃ L : pUm F,
        L = Classical.choice
            (izX.2.2 F (by simpa [hF] using D.certificate.admissible) cQ) ∧
          ∀ (T : ℝ) (hT : T ∈ F.flow.lG)
            (hpost : Nonempty (F.flow.slice T).carrier),
            letI := hpost
            W.topology T hT hpost =
              (Classical.choice (L.fZt T hT)).conclusion
def l6j
    (G54 : dBp.{u})
    (G55 : eOt.{u})
    {F : kW.{u}} {L : bIG F}
    (P : dBn F L) : Prop :=
  (∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    P.witness.effects T hT hpost =
      Classical.choice (G54.effects (P.witness.topology T hT hpost))) ∧
  (∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    ∀ jW4 : P.witness.effects T hT hpost =
        Classical.choice (G54.effects (P.witness.topology T hT hpost)),
      P.witness.children T hT hpost =
        Classical.choice (G55.components G54
          (P.witness.topology T hT hpost) (P.witness.effects T hT hpost)
          jW4 (P.witness.foq T hT hpost)))
structure jzz : Prop where
  aNP : ∀ (G38 : pUl.{u})
    (G54 : dBp.{u})
    (G55 : eOt.{u})
    {M : Type u} [Qc M] [Qr M]
    [Qt M] [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M],
    ∀ (N : aPs (M := M))
      (D : b5S N)
      {g₀' : k5}
      (F : ayb.{u} g₀')
      (hF : F.flow = D.certificate.flow)
      (W : aFb F.flow),
      (icC : IsConnected
        (Set.univ : Set (D.certificate.flow.slice 0).carrier)) →
      (afkV : ∀ x : (D.certificate.flow.slice 0).carrier,
        Subsingleton
          (FundamentalGroup (D.certificate.flow.slice 0).carrier x)) →
      x7Z G38 N D F hF W →
      (∀ (T : ℝ) (hT : T ∈ F.flow.lG)
        (hpost : Nonempty (F.flow.slice T).carrier),
        letI := hpost
        W.effects T hT hpost =
          Classical.choice (G54.effects (W.topology T hT hpost))) →
      (∀ (T : ℝ) (hT : T ∈ F.flow.lG)
        (hpost : Nonempty (F.flow.slice T).carrier),
        letI := hpost
        ∀ jW4 : W.effects T hT hpost =
          Classical.choice (G54.effects (W.topology T hT hpost)),
        W.children T hT hpost =
          Classical.choice (G55.components G54
            (W.topology T hT hpost) (W.effects T hT hpost) jW4
            (W.foq T hT hpost))) →
      Nonempty (cRb D.certificate.flow (hF ▸ W))
  pUn : ∀ (G54 : dBp.{u})
    (G55 : eOt.{u})
    {M : Type u} [Qc M] [Qr M]
    [Qt M] [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [SimplyConnectedSpace M],
    ∀ (N : aPs (M := M))
      (G : b5S N)
      (L : bIG G.certificate.flow),
      Nonempty {P : dBn G.certificate.flow L //
        l6j G54 G55 P}
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def xqd
    (dQ : ℝ → M → M) (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (hs : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (t : ℝ) : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M where
  toFun := dQ t
  invFun := dQ (-t)
  left_inv x := by rw [← hadd, neg_add_cancel, hzero]
  right_inv x := by rw [← hadd, add_neg_cancel, hzero]
  contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
theorem pFP
    {g : RiemannianMetric n M} (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x} {dQ : ℝ → M → M}
    (hV : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (hs : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (aaV : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x)) (t : ℝ) :
    (∀ x, D.aF (dQ t x) = D.aF x) ∧
      (∀ x, D.iQ (dQ t x) = D.iQ x) ∧
      ∀ x y, g.edist (dQ t x) (dQ t y) = g.edist x y := by
  let e := xqd dQ hzero hadd hs t
  have d7 (x : M) (v w : Qb (𝓡 n) x) :
      g.inner x v w = g.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    (xp6 hV aum hs aaV hzero t x v w).symm
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (D.av9 D isOpen_univ e.contMDiff.contMDiffOn
      (fun x _ => d7 x) (mem_univ x)).symm
  · intro x
    exact (D.bj7 D isOpen_univ e.contMDiff.contMDiffOn
      (fun x _ => d7 x) (mem_univ x)).symm
  · intro x y
    exact (RiemannianMetric.cN0 g g e d7 x y).symm
theorem xp1 [T3Space M] [PreconnectedSpace M]
    {g : RiemannianMetric n M} (D : aO g)
    {V : (x : M) → TangentSpace (𝓡 n) x} {dQ : ℝ → M → M}
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (aaV : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x)) (t : ℝ) :
    letI := g.toMetricSpace
    Isometry (dQ t) := by
  let := g.toMetricSpace
  intro x y
  exact (pFP D hV aum hs aaV hzero hadd t).2.2 x y
end PoincareMT.je
end
section
open Set Filter
open scoped ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xo6
    (m : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A B : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
      (f : E₃ → E₃) (U V : Set E₃) (x : E₃),
      IsOpen U → IsOpen V → x ∈ U →
      Qj ℝ ∞ A U → Qj ℝ ∞ B V → Qj ℝ ∞ f U →
      (∀ y ∈ U, (A y).IsInvertible) → (∀ y ∈ V, (B y).IsInvertible) →
      (∀ y ∈ V, ∀ v w, B y v w = B y w v) → MapsTo f U V →
      (∀ y ∈ U, ∀ v w,
        A y v w = B (f y) (fderiv ℝ f y v) (fderiv ℝ f y w)) →
      ‖f x‖ ≤ K →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ K) →
      (∀ v, a * ‖v‖ ^ 2 ≤ A x v v) →
      (∀ v, a * ‖v‖ ^ 2 ≤ B (f x) v v) →
      ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  simpa only using
    (PoincareMT.aF4.psg
      (E := E₃) m ha hK)
theorem xov
    (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E₃ → E₃)
      (B : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ) (x : E₃),
      Qh ℝ ∞ f x → Qh ℝ ∞ B (f x) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ A) →
      ‖iteratedFDeriv ℝ m (fun y => (B (f y)).bilinearComp
        (fderiv ℝ f y) (fderiv ℝ f y)) x‖ ≤ C * A := by
  simpa only using
    (Poincare.Analysis.Calculus.dEs
      (E := E₃) (F := E₃) (G := ℝ) m hD)
end PoincareMT.je
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
open adN
theorem pGd
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k i))
    (g : ∀ k, RiemannianMetric 3 (M k))
    (qO : ∀ i, ax4 (U i)
      (fun k => (g k).c7 (aeT U hU (e k i))))
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤
          (g k).c7 (aeT U hU (e k i)) x v v)
    (B : ℕ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hB : ∀ i, TendstoLocallyUniformlyOn
      (fun k => (g k).c7 (aeT U hU (e k i)))
      (B i) atTop (U i))
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (U i)) :
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := a7W hD L he c hc jG hopen hconn
    T2Space (Quotient O.setoid) ∧ SecondCountableTopology (Quotient O.setoid) ∧
      ∃ hO : buN U hU O,
        ∃ ayB : ∀ i, a7w U hU i,
          ∃ lV : bK7 U hU O ayB,
            (∀ i (x : Piece U i) v w, (ayB i).inner x v w = B i x v w) ∧
            letI := atE U hU O
            letI := aQU U hU O hO
            ∀ i (x : Piece U i) (v w : TangentSpace (𝓡 3) x),
              B i x v w = (bof U hU O hO ayB lV).inner (O.include i x)
                (mfderiv (𝓡 3) (𝓡 3) (O.include i) x v)
                (mfderiv (𝓡 3) (𝓡 3) (O.include i) x w) := by
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let O := a7W hD L he c hc jG hopen hconn
  have aNA := fun i j => ePb
    U hU hD L he c hc jG hopen hconn hsmooth g qO aBS i j
  let hO : buN U hU O :=
    cIh U hU hD L he c hc jG hopen hconn hsmooth aNA
  obtain ⟨ayB, hcoeff, lV⟩ := jBk
    U hU hD L he c hc jG hopen hconn hsmooth g B hB aHj (by
      intro i x hx
      obtain ⟨a, ha, hbound⟩ := aBS i {x} isCompact_singleton
        (singleton_subset_iff.mpr hx)
      exact ⟨a, ha, hbound.mono fun k hk v => hk x (mem_singleton x) v⟩) aNA
  refine ⟨O.ePa (eO9 hD L he c hc jG hopen hconn),
    O.gxI, hO, ayB, lV, hcoeff, ?_⟩
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let := atE U hU O
  let := aQU U hU O hO
  intro i x v w
  exact (hcoeff i x v w).symm.trans
    (faR U hU O hO ayB lV i x v w)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem x9i : ljR.{u} := by
  refine ⟨?_⟩
  intro B28 E34 U35 S36 P44 L15 U43 S45 N46 C47 E48 P48 V49 F50 G51 eyb mo
  obtain ⟨K, schedule, hepsilon, extend, start⟩ :=
    G51.x84 B28 E34 U35 S36 P44 L15 U43 S45 N46 C47 E48 P48 V49 F50
      eyb mo
  refine ⟨K, schedule, hepsilon, extend, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ N bLX delta x9j mo aix
  obtain ⟨G, hK, lKc, hdelta⟩ :=
    start N bLX delta x9j mo aix
  obtain ⟨R, hR⟩ := x9b G
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hR]
    exact hK
  · rw [hR]
    exact lKc
  · rw [hR]
    exact hdelta
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable (F : uO.{u})
  (R : bDt (bT8 F))
def blp (b : F.alS)
    (p : (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier) :
    R.e9.Point := ⟨p.1.val, (F.box b).forward p.1.val p.1.property p.2⟩
theorem f0a (b : F.alS) (x : (F.box b).carrier.carrier)
    (q : (R.oZ.interval (bdP F b)).Point × byu x) :
    blp F R b (q.1, aQI x q.2) =
      (R.cga ⟨b, x⟩).tol9 q :=
  (R.ic6 ⟨b, x⟩ q).symm
theorem iBR (b : F.alS) :
    Qi (gI 3) (gI 3) ∞ (blp F R b) := by
  intro p
  let e := edq (n := 3) p.2
  have hp : p.2 ∈ e.target := by
    rw [jYx]
    exact mem_chart_source _ p.2
  have hi := (l9l p.2).contMDiffAt
    (e.open_target.mem_nhds hp)
  have hlocal := (R.cga ⟨b, p.2⟩).smooth.contMDiffAt.comp p
    (contMDiffAt_fst.prodMk (hi.comp p contMDiffAt_snd))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds hp] with q hq
  change blp F R b q = (R.cga ⟨b, p.2⟩).tol9 (q.1, e.symm q.2)
  rw [← f0a F R b p.2 (q.1, e.symm q.2)]
  change blp F R b q = blp F R b (q.1, e (e.symm q.2))
  rw [e.right_inv hq]
theorem ytE (b : F.alS)
    (x : (F.box b).carrier.carrier)
    (q : (R.oZ.interval (bdP F b)).Point × byu x) :
    mfderiv (gI 3) (gI 3) (blp F R b)
        (q.1, aQI x q.2) ∘L
      mfderiv (gI 3) (gI 3)
        (Prod.map id (aQI x)) q =
      mfderiv (gI 3) (gI 3)
        (R.cga ⟨b, x⟩).tol9 q := by
  have hj : Qi (gI 3) (gI 3) ∞
      (Prod.map id (aQI x) :
        (R.oZ.interval (bdP F b)).Point × byu x →
        (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier) :=
    contMDiff_fst.prodMk ((eym x).comp contMDiff_snd)
  have h := mfderiv_comp q
    ((iBR F R b _).mdifferentiableAt (by simp))
    ((hj q).mdifferentiableAt (by simp))
  have heq : blp F R b ∘ Prod.map id (aQI x) =
      (R.cga ⟨b, x⟩).tol9 := funext (f0a F R b x)
  rw [heq] at h
  exact h.symm
theorem p1I (b : F.alS)
    (p : (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier) :
    Injective (mfderiv (gI 3) (gI 3) (blp F R b) p) := by
  let x : byu (n := 3) p.2 :=
    ⟨chartAt (Qa ℝ (Fin 3)) p.2 p.2, mem_chart_target _ p.2⟩
  have hx : aQI p.2 x = p.2 :=
    (chartAt (Qa ℝ (Fin 3)) p.2).left_inv (mem_chart_source _ p.2)
  have hj : Surjective (mfderiv (gI 3) (gI 3)
      (Prod.map id (aQI p.2) :
        (R.oZ.interval (bdP F b)).Point × byu p.2 →
        (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier)
      (p.1, x)) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((eym p.2 x).mdifferentiableAt (by simp)), mfderiv_id]
    exact Surjective.prodMap (fun v => ⟨v, rfl⟩)
      ((ma7 p.2 x).mfderivToContinuousLinearEquiv
        (by simp)).surjective
  have hc := (R.cga ⟨b, p.2⟩).b09 (p.1, x)
  rw [← ytE F R b p.2 (p.1, x)] at hc
  change Injective ((mfderiv (gI 3) (gI 3)
    (blp F R b) (p.1, aQI p.2 x)) ∘
    (mfderiv (gI 3) (gI 3)
      (Prod.map id (aQI p.2)) (p.1, x))) at hc
  have h := hc.of_comp_right hj
  have hp : (p.1, aQI p.2 x) = p := Prod.ext rfl hx
  exact hp ▸ h
noncomputable def cKo (b : F.alS) :
    auf R.e9 (R.oZ.interval (bdP F b))
      (F.box b).carrier.carrier where
  adn := by
    obtain ⟨U, _, hU⟩ := (F.box b).bi9
    change (F.box b).interval ⊆ F.interval
    rw [hU]
    exact inter_subset_left
  tol9 := blp F R b
  embedding := (F.ctu b).isEmbedding
  asE := fun _ => rfl
  bAu := by
    intro x
    exact (iBR F R b).comp (contMDiff_id.prodMk contMDiff_const)
  bqJ := by
    intro t x
    let y : byu (n := 3) x :=
      ⟨chartAt (Qa ℝ (Fin 3)) x x, mem_chart_target _ x⟩
    have hy : aQI x y = x :=
      (chartAt (Qa ℝ (Fin 3)) x).left_inv (mem_chart_source _ x)
    have heq : (fun s => blp F R b (s, x)) =
        (fun s => (R.cga ⟨b, x⟩).tol9 (s, y)) := by
      funext s
      rw [← f0a, hy]
    change mfderiv (𝓡∂ 1) (gI 3) (fun s => blp F R b (s, x)) t
      ((R.oZ.interval (bdP F b)).apD t) = _
    rw [heq, congrFun heq t]
    exact (R.cga ⟨b, x⟩).bqJ t y
  smooth := iBR F R b
  b09 := p1I F R b
end PoincareMT.aDq.l9
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
theorem pCD (g₀ : k5)
    {C : ℝ} (hC : 0 ≤ C) (q : ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (r : ℝ) (x : cZ) :
    bcH g₀ C q epsilon r x ≤ 1 := by
  have hb := lUz g₀ r x
  have iJ := pCj (q := q) hC hepsilon (aGN g₀ x)
  have htip := pCj (q := q) hC hepsilon (g₀.s9.radius + 4)
  unfold bcH
  have hn := mul_le_mul_of_nonneg_left iJ hb.1
  have ht := mul_le_mul_of_nonneg_left htip (sub_nonneg.mpr hb.2)
  nlinarith only [hn, ht]
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lUr (g₀ : k5)
    (N : d9 g) {x : M} (hx : x ∈ N.carrier)
    (hs : (N.dD x).2 < aoH g₀) :
    aHX g₀ N (aC9 g₀ N x) = x := by
  unfold aHX
  rw [dEO g₀ N hx, dUx g₀ _ _ hs,
    pCt g₀ _ (sub_pos.mpr hs)]
  simp only [sub_sub_cancel]
  exact bk7 N hx
theorem pCE (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    aC9 g₀ N x ≠ chF g₀ (cCd g₀ N) ↔
      (N.dD x).2 < aoH g₀ := by
  constructor
  · intro hne
    exact lt_of_not_ge (fun hge => hne (pCF g₀ N hx hge))
  · intro hs heq
    have hne := lUv g₀
      ((N.dD x).1, aoH g₀ - (N.dD x).2)
      (sub_pos.mpr hs)
    apply hne
    have h := congrArg (asw g₀ (apN g₀ N.epsilon)) heq
    rw [dEO g₀ N hx, dUx g₀ _ _ hs] at h
    exact h
theorem pCh (g₀ : k5)
    (N : d9 g) {x : M} (hx : x ∈ N.carrier)
    (hs : (N.dD x).2 < aoH g₀) :
    asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x) ≠ 0 := by
  rw [dEO g₀ N hx, dUx g₀ _ _ hs]
  exact lUv g₀ _ (sub_pos.mpr hs)
theorem xhF (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.carrier) (hs : (N.dD x).2 < aoH g₀)
    (v : Qb (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) = v := by
  have hc := (fWL g₀ N hx hs).mdifferentiableAt (by simp)
  have hF := (dUw g₀ N j8
    (pCh g₀ N hx hs)).mdifferentiableAt (by simp)
  have wD : x ∈ N.region (-N.epsilon⁻¹) (aoH g₀) :=
    ⟨hx, (N.aa3 x hx).2.1, hs⟩
  have hinv : aHX g₀ N ∘ aC9 g₀ N =ᶠ[nhds x] id := by
    filter_upwards [(bXK N _ _).mem_nhds wD] with y hy
    exact lUr g₀ N hy.1 hy.2.2
  have hcomp := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hF hc, mfderiv_id] at hcomp
  exact congrArg (fun L => L v) hcomp
theorem pCH (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (v : Qb (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hf := (dEf N hx).mdifferentiableAt (by simp)
  have hk := (cSZ N
    (N.aa3 x hx)).mdifferentiableAt (by simp)
  have hinv : N.cO ∘ N.dD =ᶠ[nhds x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact bk7 N hy
  have hcomp := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hk hf, mfderiv_id] at hcomp
  exact congrArg (fun L => L v) hcomp
theorem pCC (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (v : Qb (𝓡 3) x) :
    (1 - 6 * N.epsilon) * (ada 0) (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) ≤
      N.connection.aF N.center * g.inner x v v := by
  have h := xhO N (N.dD x)
    (N.aa3 x hx).2
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v)
  unfold oP at h
  rw [pCH N hx, bk7 N hx] at h
  exact h
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem jSo (N : d9 g) :
    N.region (-N.epsilon⁻¹) 0 ∪ N.lK ⊆ N.region (-N.epsilon⁻¹) 1 := by
  intro x hx
  have hret := (gGW N).mp hx
  exact ⟨hret.1, (N.aa3 x hret.1).2.1, by linarith [hret.2]⟩
set_option backward.isDefEq.respectTransparency false in
theorem xhH (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : y ∈ aC9 g₀ N '' N.region (-N.epsilon⁻¹) 1)
    (v : Qb (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) (aHX g₀ N y)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y v) = v := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hF := (dUw g₀ N j8
    (jSp g₀ N hx)).mdifferentiableAt (by simp)
  have hc : Qs (𝓡 3) (𝓡 3) (aC9 g₀ N)
      (aHX g₀ N (aC9 g₀ N x)) := by
    rw [fWA g₀ N hx]
    exact ((jRX g₀ N x hx).contMDiffAt
      ((bXK N _ _).mem_nhds hx)).mdifferentiableAt (by simp)
  have hinv : aC9 g₀ N ∘ aHX g₀ N =ᶠ[nhds (aC9 g₀ N x)]
      id := Filter.Eventually.of_forall (fmB g₀ N j8)
  have hcomp := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp _ hc hF, mfderiv_id] at hcomp
  exact congrArg (fun L => L v) hcomp
set_option backward.isDefEq.respectTransparency false in
theorem xhI (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : y ∈ aC9 g₀ N '' (N.region (-N.epsilon⁻¹) 0 ∪ N.lK))
    (v w : Qb (𝓡 3) y) :
    g.inner (aHX g₀ N y)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y v)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y w) =
        (a0X g₀ N j8 C q eta r aaY jh hr).inner y v w := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hxC := jSo N hx
  have hcomp (z : Qb (𝓡 3) (aC9 g₀ N x)) :
      mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x
        (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) (aC9 g₀ N x) z) = z := by
    have h := xhH g₀ N j8 ⟨x, hxC, rfl⟩ z
    rw [fWA g₀ N hxC] at h
    exact h
  have hm := lTJ g₀ N j8 C q eta r aaY jh hr hq hrA hx
    (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) (aC9 g₀ N x) v)
    (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) (aC9 g₀ N x) w)
  rw [hcomp, hcomp] at hm
  rw [fWA g₀ N hxC]
  exact hm.symm
theorem xeS (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    {x y : M} (hx : x ∈ N.region (-N.epsilon⁻¹) 0 ∪ N.lK)
    (hy : y ∈ N.region (-N.epsilon⁻¹) 0 ∪ N.lK) :
    adk (a0X g₀ N j8 C q eta r aaY jh hr)
        (aC9 g₀ N '' (N.region (-N.epsilon⁻¹) 0 ∪ N.lK))
        (aC9 g₀ N x) (aC9 g₀ N y) =
      adk g (N.region (-N.epsilon⁻¹) 0 ∪ N.lK) x y := by
  refine xhJ g
    (a0X g₀ N j8 C q eta r aaY jh hr)
    (k := aHX g₀ N) ?_ ?_ ?_ ?_ ?_ hx hy
  · intro z hz
    have hzC := jSo N hz
    exact (jRX g₀ N z hzC).contMDiffAt
      ((bXK N _ _).mem_nhds hzC)
  · rintro _ ⟨z, hz, rfl⟩
    exact dUw g₀ N j8
      (jSp g₀ N (jSo N hz))
  · intro z hz
    exact fWA g₀ N (jSo N hz)
  · intro z hz v w
    exact lTJ g₀ N j8 C q eta r aaY jh hr hq hrA hz v w
  · intro z hz v w
    exact xhI g₀ N j8 C q eta r aaY jh hr hq hrA hz v w
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.adY
section Calculus
variable {E F G H : Type*}
  [Qd E] [Qk ℝ E]
  [Qd F] [Qk ℝ F]
  [Qd G] [Qk ℝ G]
  [Qd H] [Qk ℝ H]
theorem eSA {f : E → F} {K : Set E}
    (hK : Qm K) (hf : ∀ x ∈ K, Qh ℝ ∞ f x) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : ℕ, j ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  classical
  have hc (i : Fin (m + 1)) : ContinuousOn (iteratedFDeriv ℝ (i : ℕ) f) K :=
    fun x hx => ((hf x hx).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  choose C hC using fun i : Fin (m + 1) => hK.exists_bound_of_continuousOn (hc i)
  let B := 1 + ∑ i : Fin (m + 1), max (C i) 0
  have hsum : 0 ≤ ∑ i : Fin (m + 1), max (C i) 0 :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨B, by dsimp [B]; linarith only [hsum], ?_⟩
  intro j hj x hx
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  calc
    _ ≤ C i := hC i x hx
    _ ≤ max (C i) 0 := le_max_left _ _
    _ ≤ ∑ k : Fin (m + 1), max (C k) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    _ ≤ B := by dsimp [B]; linarith
theorem lLF
    {f : E → ℝ} {g : E → F} {x : E}
    (hf : Qh ℝ ∞ f x) (hg : Qh ℝ ∞ g x) (m : ℕ)
    {A B : ℝ} (hA0 : 0 ≤ A) (_hB0 : 0 ≤ B)
    (hA : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hB : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y • g y) x‖ ≤ 2 ^ m * A * B := by
  have hsum : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  apply (Poincare.Analysis.Calculus.dDl hf hg m).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (Nat.cast_nonneg _))
        (hB (m - j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA0)
    _ = 2 ^ m * A * B := by rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
theorem fTe
    {f : E → F} {g : F → G} {x : E}
    (hf : Qh ℝ ∞ f x) (hg : Qh ℝ ∞ g (f x)) (m : ℕ)
    {A B : ℝ} (hB1 : 1 ≤ B)
    (hA : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A)
    (hB : ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤ m.factorial * A * B ^ m := by
  apply Poincare.Analysis.Calculus.cyN hf hg m hA
  intro j hj hjm
  exact (hB j hj hjm).trans (le_self_pow₀ hB1 (Nat.ne_of_gt hj))
theorem pD6
    (L : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Qh ℝ ∞ f x) (hg : Qh ℝ ∞ g x) (m : ℕ)
    (hL : ‖L‖ ≤ 1) {A B : ℝ} (hA0 : 0 ≤ A) (_hB0 : 0 ≤ B)
    (hA : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hB : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => L (f y) (g y)) x‖ ≤ 2 ^ m * A * B := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (Filter.inter_mem hs ht)
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω)) hL
  simp only [iteratedFDerivWithin_of_isOpen _ hvo hxv] at h
  have hsum : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  apply h.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (Nat.cast_nonneg _))
        (hB (m - j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA0)
    _ = 2 ^ m * A * B := by rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
end Calculus
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def gG5 (theta : aZ) : E₃ →L[ℝ] E₂ :=
  letI : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-theta))).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ℝ ∙ (↑(-theta) : E₃))ᗮ.orthogonalProjectionOnto
theorem xk0 (theta : aZ) :
    ‖gG5 theta‖ ≤ 1 := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  apply (gG5 theta).opNorm_le_bound zero_le_one
  intro x
  change ‖(OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-theta))).repr
      ((ℝ ∙ (↑(-theta) : E₃))ᗮ.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
  simpa only [LinearIsometryEquiv.norm_map, one_mul] using
    Submodule.norm_orthogonalProjectionOnto_apply_le
      (ℝ ∙ (↑(-theta) : E₃))ᗮ x
theorem xk1 (theta y : aZ) :
    chartAt E₂ theta y = (2 / (1 + inner ℝ (theta : E₃) (y : E₃))) •
      gG5 theta (y : E₃) := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  change (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (-theta))).repr
      (stereographic (norm_eq_of_mem_sphere (-theta)) y) = _
  rw [stereographic_apply, map_smul]
  congr 1
  change 2 / (1 - inner ℝ (-(theta : E₃)) (y : E₃)) = _
  rw [inner_neg_left, sub_neg_eq_add]
noncomputable def jSK (g₀ : k5)
    (x : cZ) : E₃ := ((bcG g₀ x).1 : E₃)
theorem pD7 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    Qh ℝ ∞ (jSK g₀) x := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  have hA := (gGV g₀ x (by simpa using hx)).contMDiffAt
    (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  exact ((contMDiff_coe_sphere (n := 2) (m := ∞)
    (bcG g₀ x).1).comp x hA.fst).contDiffAt
noncomputable def cu1 (g₀ : k5)
    (theta : aZ) (s : ℝ) (p : cZ) : E₃ :=
  aqK.symm
    ((chartAt E₂ theta) (bcG g₀ p).1,
      aGN g₀ p - s)
theorem xkW (g₀ : k5)
    (x : cZ) :
    cu1 g₀ (bcG g₀ x).1
      (aGN g₀ x) x = 0 := by
  simp [cu1, aVm]
theorem lVh (g₀ : k5)
    (theta : aZ) (s : ℝ) {x : cZ} (hx : x ≠ 0)
    (lC : (bcG g₀ x).1 ∈ (chartAt E₂ theta).source) :
    Qh ℝ ∞ (cu1 g₀ theta s) x := by
  have hA := (gGV g₀ x (by simpa using hx)).contMDiffAt
    (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  have hc := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas theta) lC
  have fO : Qh ℝ ∞
      (fun p => (chartAt E₂ theta) (bcG g₀ p).1) x :=
    (hc.comp x hA.fst).contDiffAt
  exact aqK.symm.contDiff.contDiffAt.comp x
    (fO.prodMk ((eb6 g₀ hx).sub contDiffAt_const))
theorem xkX (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    Qh ℝ ∞ (cu1 g₀
      (bcG g₀ x).1 (aGN g₀ x)) x :=
  lVh g₀ _ _ hx (mem_chart_source E₂ _)
theorem xkV (g₀ : k5)
    {K : Set cZ} (hK : Qm K) (hK0 : ∀ x ∈ K, x ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (cu1 g₀
        (bcG g₀ x).1 (aGN g₀ x)) x‖ ≤ C := by
  obtain ⟨U, hU1, hU⟩ := eSA hK
    (fun x hx => pD7 g₀ (hK0 x hx)) m
  obtain ⟨V, hV1, hV⟩ := eSA hK
    (fun x hx => eb6 g₀ (hK0 x hx)) m
  let r : ℝ → ℝ := fun t => 2 / (1 + t)
  have hr : Qh ℝ ∞ r 1 :=
    contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by norm_num)
  obtain ⟨A, hA1, hA⟩ := eSA
    (isCompact_singleton (x := (1 : ℝ)))
    (f := r) (fun x hx => by simpa only [Set.mem_singleton_iff.mp hx] using hr) m
  let W : ℝ := m.factorial * A * U ^ m
  let T : ℝ := (2 : ℝ) ^ m * W * U + 2 * V
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨1 + ‖aqK.symm.toContinuousLinearMap‖ * T,
    le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hT0), ?_⟩
  intro x hx j hj
  let theta : aZ := (bcG g₀ x).1
  let u : cZ → ℝ := fun p => inner ℝ (theta : E₃)
    (jSK g₀ p)
  let v : cZ → E₂ := gG5 theta ∘ jSK g₀
  have hy : Qh ℝ ∞ (jSK g₀) x :=
    pD7 g₀ (hK0 x hx)
  have hus : Qh ℝ ∞ u x := (innerSL ℝ (theta : E₃)).contDiff.contDiffAt.comp x hy
  have hvs : Qh ℝ ∞ v x :=
    (gG5 theta).contDiff.contDiffAt.comp x hy
  have hux : u x = 1 := by
    change inner ℝ (theta : E₃) (theta : E₃) = 1
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hub (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l u x‖ ≤ U := by
    have h := (innerSL ℝ (theta : E₃)).norm_iteratedFDeriv_comp_left hy
      (by exact_mod_cast le_top : (l : ℕ∞ω) ≤ ∞)
    simpa only [u, Function.comp_def, innerSL_apply_apply,
      innerSL_apply_norm, norm_eq_of_mem_sphere, one_mul] using
      h.trans (mul_le_mul_of_nonneg_left (hU l hl x hx) (norm_nonneg _))
  have hvb (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l v x‖ ≤ U := by
    apply ((gG5 theta).norm_iteratedFDeriv_comp_left hy
      (by exact_mod_cast le_top : (l : ℕ∞ω) ≤ ∞)).trans
    exact (mul_le_mul_of_nonneg_left (hU l hl x hx) (norm_nonneg _)).trans
      (mul_le_of_le_one_left hU0 (xk0 theta))
  have hrs : Qh ℝ ∞ (r ∘ u) x := (hux ▸ hr).comp x hus
  have hrb (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l (r ∘ u) x‖ ≤ W := by
    apply (fTe hus (hux ▸ hr) l hU1
      (fun k hk => by rw [hux]; exact hA k (hk.trans hl) 1 rfl)
      (fun k _ hk => hub k (hk.trans hl))).trans
    dsimp [W]
    gcongr
  have fO : (fun p => (chartAt E₂ theta) (bcG g₀ p).1) =
      fun p => (r ∘ u) p • v p := by
    funext p
    exact xk1 theta (bcG g₀ p).1
  have gG6 : Qh ℝ ∞
      (fun p => (chartAt E₂ theta) (bcG g₀ p).1) x := by
    rw [fO]
    exact hrs.smul hvs
  have lVi : ‖iteratedFDeriv ℝ j
      (fun p => (chartAt E₂ theta) (bcG g₀ p).1) x‖ ≤
      (2 : ℝ) ^ m * W * U := by
    rw [fO]
    apply (lLF hrs hvs j hW0 hU0
      (fun l hl => hrb l (hl.trans hj)) (fun l hl => hvb l (hl.trans hj))).trans
    gcongr
    norm_num
  have gCe : Qh ℝ ∞
      (fun p => aGN g₀ p - aGN g₀ x) x :=
    (eb6 g₀ (hK0 x hx)).sub contDiffAt_const
  have xk2 : ‖iteratedFDeriv ℝ j
      (fun p => aGN g₀ p - aGN g₀ x) x‖ ≤ 2 * V := by
    rw [fun_iteratedFDeriv_sub_apply
      ((eb6 g₀ (hK0 x hx)).of_le
        (by exact_mod_cast le_top)) contDiffAt_const]
    apply (norm_sub_le _ _).trans
    have hc : ‖iteratedFDeriv ℝ j
        (fun _ : cZ => aGN g₀ x) x‖ ≤ V := by
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hV 0 (Nat.zero_le _) x hx
      | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hV0
    linarith [hV j hj x hx]
  let pair := fun p => ((chartAt E₂ theta) (bcG g₀ p).1,
    aGN g₀ p - aGN g₀ x)
  have aqI : Qh ℝ ∞ pair x := gG6.prodMk gCe
  have xk3 : ‖iteratedFDeriv ℝ j pair x‖ ≤ T := by
    rw [iteratedFDeriv_prodMk gG6 gCe (by exact_mod_cast le_top),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le (lVi.trans (le_add_of_nonneg_right (by positivity)))
      (xk2.trans (le_add_of_nonneg_left (by positivity)))
  have hcomp := aqK.symm.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
    aqI (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDeriv ℝ j
    (aqK.symm.toContinuousLinearMap ∘ pair) x‖ ≤ _
  exact hcomp.trans ((mul_le_mul_of_nonneg_left xk3 (norm_nonneg _)).trans (by linarith))
theorem peR
    {B : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ} {f : E₃ → E₃} {x : E₃}
    (hf : Qh ℝ ∞ f x) (hB : Qh ℝ ∞ B (f x)) (m : ℕ)
    {A C : ℝ} (hA0 : 0 ≤ A) (hC1 : 1 ≤ C)
    (hBj : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j B (f x)‖ ≤ A)
    (hfj : ∀ j, 1 ≤ j → j ≤ m + 1 → ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun y => (B (f y)).bilinearComp
      (fderiv ℝ f y) (fderiv ℝ f y)) x‖ ≤
        (2 ^ m * 2 ^ m * m.factorial * C ^ m * C * C) * A := by
  let A0 : ℝ := m.factorial * A * C ^ m
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have eI2 : 0 ≤ A0 := by dsimp [A0]; positivity
  have hBs : Qh ℝ ∞ (B ∘ f) x := hB.comp x hf
  have hds : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
  have a34 (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (B ∘ f) x‖ ≤ A0 := by
    apply (fTe hf hB j hC1
      (fun l hl => hBj l (hl.trans hj))
      (fun l hl hlm => hfj l hl (by omega))).trans
    dsimp [A0]
    gcongr
  have crV (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ C := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hfj (j + 1) (by omega) (by omega)
  let first : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    fun y => (B (f y)).comp (fderiv ℝ f y)
  have gG6 : Qh ℝ ∞ first x := hBs.clm_comp hds
  have lVi (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j first x‖ ≤ (2 : ℝ) ^ m * A0 * C := by
    apply (pD6
      (ContinuousLinearMap.compL ℝ E₃ E₃ (E₃ →L[ℝ] ℝ)) hBs hds j
      (ContinuousLinearMap.norm_compL_le _ _ _ _) eI2 hC0
      (fun l hl => a34 l (hl.trans hj))
      (fun l hl => crV l (hl.trans hj))).trans
    gcongr
    norm_num
  let lVj : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y => (first y).flip
  have xk4 : Qh ℝ ∞ lVj x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ).contDiff.contDiffAt.comp x gG6
  have xk5 (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j lVj x‖ ≤ (2 : ℝ) ^ m * A0 * C := by
    change ‖iteratedFDeriv ℝ j
      (ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ ∘ first) x‖ ≤ _
    rw [(ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ).norm_iteratedFDeriv_comp_left]
    exact lVi j hj
  let second : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    fun y => (lVj y).comp (fderiv ℝ f y)
  have kJ : ‖iteratedFDeriv ℝ m second x‖ ≤
      2 ^ m * (2 ^ m * A0 * C) * C :=
    pD6
      (ContinuousLinearMap.compL ℝ E₃ E₃ (E₃ →L[ℝ] ℝ)) xk4 hds m
      (ContinuousLinearMap.norm_compL_le _ _ _ _) (by positivity) hC0 xk5 crV
  change ‖iteratedFDeriv ℝ m
    (ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ ∘ second) x‖ ≤ _
  rw [(ContinuousLinearMap.flipₗᵢ ℝ E₃ E₃ ℝ).norm_iteratedFDeriv_comp_left]
  exact kJ.trans_eq (by dsimp [A0]; ring)
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.adY
open abq
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable def aXp {k : ℕ}
    (T : r6 3 E k) (a : Fin k → Fin 3) (x : E) : ℝ :=
  T x (fun i => e (a i))
noncomputable def cBP (g : RiemannianMetric 3 E)
    (a b c : Fin 3) (x : E) : ℝ :=
  inner ℝ (e a) (aaZ g.jd x (e b) (e c))
theorem ewa (g : RiemannianMetric 3 E)
    (a b c : Fin 3) : Qn ℝ ∞ (cBP g a b c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact contDiffAt_const.inner ℝ
    (((aOg (g.afL x)
      (g.akx x)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
theorem cSY {k : ℕ}
    {T : r6 3 E k} (hT : vX T)
    (a : Fin k → Fin 3) : Qn ℝ ∞ (aXp T a) := by
  have hc := hT.2 Set.univ isOpen_univ (fun i _ => e (a i)) (fun i => by
    apply contMDiffOn_univ.mpr
    intro y
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := e (a i))⟩)
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp hc)
theorem iqJ {g : RiemannianMetric 3 E}
    (D : aO g) {k : ℕ} {T : r6 3 E k}
    (hT : vX T) (a : Fin (k + 1) → Fin 3) (x : E) :
    aXp (D.j7 T) a x =
      fderiv ℝ (aXp T (fun i => a i.succ)) x (e (a 0)) -
      ∑ i : Fin k, ∑ b : Fin 3,
        cBP g b (a 0) (a i.succ) x *
          aXp T (Function.update (fun j => a j.succ) i b) x := by
  classical
  have h := D.dNo hT
    (q := id) (V := fun i _ => e (a i.succ)) (p := x)
    differentiableAt_id (fun i => differentiableAt_const (e (a i.succ))) (e (a 0))
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply,
    aO.c76, ah8.bp4,
    fderiv_const_apply, zero_apply, zero_add] at h
  have aWX : Fin.cons (e (a 0)) (fun i => e (a i.succ)) = fun i => e (a i) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [aWX] at h
  change fderiv ℝ (aXp T (fun i => a i.succ)) x (e (a 0)) =
    aXp (D.j7 T) a x + _ at h
  rw [eq_sub_iff_add_eq]
  convert h.symm using 2
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨A, hA⟩ := hT.1 x
  simp_rw [aXp, hA]
  rw [← (e).sum_repr'
    (aaZ g.jd x (e (a 0)) (e (a i.succ)))]
  rw [A.map_update_sum]
  simp only [A.map_update_smul, smul_eq_mul, cBP]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply congrArg A
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]
theorem jOc (g : RiemannianMetric 3 E)
    {K : Set E} (hK : Qm K) (j : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ a b c : Fin 3, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (cBP g a b c) x‖ ≤ G := by
  classical
  choose A hA using fun a b c : Fin 3 => hK.exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedFDeriv
      (m := j) (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      (ewa g a b c)).continuousOn)
  let G := 1 + ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (A a b c) 0
  have hsum : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (A a b c) 0 := by
    positivity
  refine ⟨G, by dsimp [G]; linarith only [hsum], ?_⟩
  intro a b c x hx
  apply (hA a b c x hx).trans
  refine (le_max_left (A a b c) 0).trans ?_
  have hc : max (A a b c) 0 ≤ ∑ c : Fin 3, max (A a b c) 0 :=
    Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ c)
  have hb : (∑ c : Fin 3, max (A a b c) 0) ≤
      ∑ b : Fin 3, ∑ c : Fin 3, max (A a b c) 0 :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _))
      (Finset.mem_univ b)
  have ha : (∑ b : Fin 3, ∑ c : Fin 3, max (A a b c) 0) ≤
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, max (A a b c) 0 :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => le_max_right _ _))) (Finset.mem_univ a)
  exact (hc.trans (hb.trans ha)).trans (by dsimp [G]; linarith)
theorem xkH
    {g : RiemannianMetric 3 E} (D : aO g)
    {K : Set E} (hK : Qm K) (k j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : r6 3 E k),
      vX T → ∀ rho : ℝ, 0 ≤ rho → ∀ x ∈ K,
      (∀ l : ℕ, l ≤ j + m → ∀ a : Fin k → Fin 3,
        ‖iteratedFDeriv ℝ l (aXp T a) x‖ ≤ rho) →
      ∀ a : Fin (k + m) → Fin 3,
        ‖iteratedFDeriv ℝ j
          (aXp (D.aaC T m) a) x‖ ≤
            C * rho := by
  classical
  induction m generalizing j with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro T hT rho jD x hx hbase a
      simpa only [aO.aaC, one_mul] using
        hbase j (by omega) a
  | succ m ih =>
      obtain ⟨A, hA, aUl⟩ := ih (j + 1)
      choose C hC bpU using fun l : Fin (j + 1) => ih l
      choose G hG a1t using fun l : Fin (j + 1) =>
        jOc g hK l
      let D0 := 1 + ∑ l : Fin (j + 1), C l
      have hD0 : 0 < D0 := by
        have hsum : 0 ≤ ∑ l : Fin (j + 1), C l :=
          Finset.sum_nonneg (fun l _ => (hC l).le)
        dsimp [D0]
        linarith only [hsum]
      have fUY (l : Fin (j + 1)) : C l ≤ D0 := by
        have h := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ l)
        dsimp [D0]
        linarith only [h]
      let S := ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * D0
      have hS : 0 ≤ S := by
        apply Finset.sum_nonneg
        intro l _
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG l).le) hD0.le
      refine ⟨A + (k + m : ℕ) * 3 * S, by positivity, ?_⟩
      intro T hT rho jD x hx hbase a
      let Tm := D.aaC T m
      have hTm : vX Tm :=
        D.bdw hT m
      have nW (l : ℕ) (hl : l ≤ j) (b : Fin (k + m) → Fin 3) :
          ‖iteratedFDeriv ℝ l (aXp Tm b) x‖ ≤ D0 * rho := by
        let l' : Fin (j + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
        exact (bpU l' T hT rho jD x hx (fun s hs b => hbase s (by
          dsimp [l'] at hs
          omega) b) b).trans (mul_le_mul_of_nonneg_right (fUY l') jD)
      have ad7 (b c d : Fin 3) (t : Fin (k + m) → Fin 3) :
          ‖iteratedFDeriv ℝ j (fun y => cBP g b c d y *
            aXp Tm t y) x‖ ≤ S * rho := by
        have h := Poincare.Analysis.Calculus.dDl
          (x := x)
          (ewa g b c d).contDiffAt
          (cSY hTm t).contDiffAt j
        simp only [smul_eq_mul] at h
        apply h.trans
        rw [← Fin.sum_univ_eq_sum_range]
        calc
          _ ≤ ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * (D0 * rho) := by
            apply Finset.sum_le_sum
            intro l _
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (a1t l b c d x hx) (Nat.cast_nonneg _)
            · exact nW (j - l) (Nat.sub_le _ _) t
            · exact norm_nonneg _
            · exact mul_nonneg (Nat.cast_nonneg _) (hG l).le
          _ = S * rho := by simp only [S, Finset.sum_mul, mul_assoc]
      have hderiv : ‖iteratedFDeriv ℝ j (fun y =>
          fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0))) x‖ ≤
            A * rho := by
        have h := norm_iteratedFDeriv_clm_apply_const (x := x)
          ((cSY hTm (fun i => a i.succ)).contDiffAt.fderiv_right
            (m := ∞) (by simp)) (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
          (c := e (a 0))
        simp only [(e).norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv] at h
        exact h.trans (aUl T hT rho jD x hx
          (fun s hs b => hbase s (by omega) b) _)
      let H (i : Fin (k + m)) (b : Fin 3) (y : E) :=
        cBP g b (a 0) (a i.succ) y *
          aXp Tm (Function.update (fun l => a l.succ) i b) y
      have hH (i : Fin (k + m)) (b : Fin 3) : Qh ℝ ∞ (H i b) x :=
        (ewa g b (a 0) (a i.succ)).contDiffAt.mul
          (cSY hTm _).contDiffAt
      have hsum : ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ b, H i b y) x‖ ≤
          (k + m : ℕ) * 3 * S * rho := by
        calc
          _ ≤ ∑ i : Fin (k + m), ‖iteratedFDeriv ℝ j (fun y => ∑ b, H i b y) x‖ :=
            cJz _ (fun i => ContDiffAt.sum (fun b _ => hH i b)) j
          _ ≤ ∑ i : Fin (k + m), ∑ b : Fin 3, ‖iteratedFDeriv ℝ j (H i b) x‖ :=
            Finset.sum_le_sum (fun i _ => cJz _ (hH i) j)
          _ ≤ ∑ _i : Fin (k + m), ∑ _b : Fin 3, S * rho :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun b _ =>
              ad7 b (a 0) (a i.succ) _))
          _ = _ := by simp; ring
      have heq : aXp (D.aaC T (m + 1)) a =
          fun y => fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0)) -
            ∑ i, ∑ b, H i b y :=
        funext (iqJ D hTm a)
      have hds : Qh ℝ ∞ (fun y =>
          fderiv ℝ (aXp Tm (fun i => a i.succ)) y (e (a 0))) x :=
        ((cSY hTm _).contDiffAt.fderiv_right
          (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hss : Qh ℝ ∞ (fun y => ∑ i, ∑ b, H i b y) x :=
        ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun b _ => hH i b))
      rw [heq, fun_iteratedFDeriv_sub_apply
        (hds.of_le (by exact_mod_cast le_top)) (hss.of_le (by exact_mod_cast le_top))]
      exact (norm_sub_le _ _).trans ((add_le_add hderiv hsum).trans_eq (by ring))
theorem xkI
    {g : RiemannianMetric 3 E} (D : aO g) {k : ℕ}
    {T S : r6 3 E k} {x : E} (h : ∀ᶠ y in nhds x, T y = S y) :
    ∀ᶠ y in nhds x, D.j7 T y = D.j7 S y := by
  filter_upwards [h.eventually_nhds] with y hy
  funext v
  have heq : (fun z => T z (fun i => FiberBundle.extend E (v i.succ) z)) =ᶠ[nhds y]
      (fun z => S z (fun i => FiberBundle.extend E (v i.succ) z)) := by
    filter_upwards [hy] with z hz
    rw [hz]
  unfold aO.j7
  have hd : mvfderiv (𝓡 3)
      (fun z => T z (fun i => FiberBundle.extend E (v i.succ) z)) y =
      mvfderiv (𝓡 3) (fun z => S z (fun i => FiberBundle.extend E (v i.succ) z)) y :=
    heq.mfderiv_eq
  rw [hd, hy.self_of_nhds]
theorem eTz
    {g : RiemannianMetric 3 E} (D : aO g) {k : ℕ}
    {T S : r6 3 E k} {x : E} (h : ∀ᶠ y in nhds x, T y = S y) (m : ℕ) :
    ∀ᶠ y in nhds x, D.aaC T m y =
      D.aaC S m y := by
  induction m with
  | zero => exact h
  | succ m ih => exact xkI D ih
theorem ebg {B : E → Bilin} (hB : Qn ℝ ∞ B) :
    vX (k := 2) (fun x v => B x (v 0) (v 1)) := by
  constructor
  · intro x
    refine ⟨{
      toFun := fun v => B x (v 0) (v 1)
      map_update_add' := ?_
      map_update_smul' := ?_ }, fun _ => rfl⟩
    · intro _ v i a b
      fin_cases i <;> simp [map_add]
    · intro _ v i c a
      fin_cases i <;> simp [map_smul, smul_apply]
  · intro U hU X hX x hx
    have hXi (i : Fin 2) : Qh ℝ ∞ (X i) x := by
      have h := (Bundle.contMDiffAt_totalSpace.mp ((hX i).contMDiffAt (hU.mem_nhds hx))).2
      simpa using contMDiffAt_iff_contDiffAt.mp h
    exact (contMDiffAt_iff_contDiffAt.mpr
      ((hB.contDiffAt.clm_apply (hXi 0)).clm_apply (hXi 1))).contMDiffWithinAt
theorem flp {B : E → Bilin} {U : Set E}
    (hU : IsOpen U) (hB : Qj ℝ ∞ B U) {x : E} (hx : x ∈ U) :
    ∃ A : E → Bilin, Qn ℝ ∞ A ∧ A =ᶠ[nhds x] B := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let f : ContDiffBump x :=
    { rIn := d / 4
      rOut := d / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith only [hd] }
  have hsupp : tsupport f ⊆ U := by
    rw [f.tsupport_eq]
    intro y hy
    apply hball
    have hdist : dist y x ≤ d / 2 := hy
    exact hdist.trans_lt (half_lt_self hd)
  refine ⟨fun y => f y • B y, contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_⟩
  · by_cases hy : y ∈ tsupport f
    · exact f.contDiff.contDiffAt.smul (hB.contDiffAt (hU.mem_nhds (hsupp hy)))
    · apply (contDiffAt_const (c := (0 : Bilin))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]
theorem xkJ (g : RiemannianMetric 3 E)
    {K : Set E} (hK : Qm K) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E, g.inner x v v = 1 → ‖v‖ ≤ L := by
  have hg : Qn ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨c, hc, hbound⟩ := bVW hK hg.continuous.continuousOn
    (fun x _ v hv => g.pos x v hv)
  refine ⟨1 + 1 / c, by positivity, ?_⟩
  intro x hx v hv
  have hsq : ‖v‖ ^ 2 ≤ 1 / c := by
    apply (le_div_iff₀ hc).mpr
    have h := hbound x hx v
    change c * ‖v‖ ^ 2 ≤ g.inner x v v at h
    nlinarith only [h, hv]
  nlinarith only [hsq, sq_nonneg (‖v‖ - 1 / 2)]
theorem lLD {k : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin k => E) ℝ) {rho L : ℝ}
    (jD : 0 ≤ rho) (_hL : 0 ≤ L)
    (hA : ∀ a : Fin k → Fin 3, |A (fun i => e (a i))| ≤ rho)
    (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ L) :
    |A v| ≤ (3 : ℝ) ^ k * L ^ k * rho := by
  have hprod : (∏ i, ‖v i‖) ≤ L ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, L :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hv i)
      _ = _ := by simp
  exact (pBB A jD hA v).trans
    ((mul_le_mul_of_nonneg_left hprod (mul_nonneg (by positivity) jD)).trans_eq (by ring))
theorem xkK (g : RiemannianMetric 3 E)
    {K : Set E} (hK : Qm K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : r6 3 E k) (x : E), x ∈ K →
      (∃ A : MultilinearMap ℝ (fun _ : Fin k => E) ℝ, ∀ v, T x v = A v) →
      ∀ rho : ℝ, 0 ≤ rho →
      (∀ a : Fin k → Fin 3, |aXp T a x| ≤ rho) →
        g.acp T x ≤ C * rho := by
  classical
  obtain ⟨L, hL, biT⟩ := xkJ g hK
  let A0 := (3 : ℝ) ^ k * L ^ k
  have hA0 : 0 < A0 := by dsimp [A0]; positivity
  refine ⟨Real.sqrt ((3 : ℝ) ^ k) * A0, by positivity, ?_⟩
  intro T x hx hT rho jD hcoeff
  obtain ⟨A, hA⟩ := hT
  let b := g.orthonormalBasis x
  have hunit (i : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      g.inner x (b i) (b i) = 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : E → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have xO (a : Fin k → Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      |T x (fun i => b (a i))| ≤ A0 * rho := by
    rw [hA]
    exact lLD A jD hL.le
      (fun c => by simpa only [aXp, hA] using hcoeff c)
      _ (fun i => biT x hx _ (hunit (a i)))
  have hdim : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    simp [TangentSpace]
  have hsq : (∑ a : Fin k → Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
      (T x (fun i => b (a i))) ^ 2) ≤ (3 : ℝ) ^ k * (A0 * rho) ^ 2 := by
    calc
      _ ≤ ∑ _a : Fin k → Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
          (A0 * rho) ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [← pow_two, sq_abs] using
          (mul_self_le_mul_self (abs_nonneg _) (xO a))
      _ = _ := by simp [hdim]
  change Real.sqrt _ ≤ _
  apply (Real.sqrt_le_sqrt hsq).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hA0.le jD)]
  ring
theorem xkL
    {g : RiemannianMetric 3 E} (D : aO g)
    {K : Set E} (hK : Qm K) (k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : r6 3 E k),
      vX T → ∀ rho : ℝ, 0 ≤ rho → ∀ x ∈ K,
      (∀ l : ℕ, l ≤ m → ∀ a : Fin k → Fin 3,
        ‖iteratedFDeriv ℝ l (aXp T a) x‖ ≤ rho) →
      g.acp (D.aaC T m) x ≤ C * rho := by
  obtain ⟨A, hA, aUl⟩ := xkH D hK k 0 m
  obtain ⟨B, hB, a34⟩ := xkK g hK (k + m)
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro T hT rho jD x hx hbase
  have hTm := D.bdw hT m
  have hc (a : Fin (k + m) → Fin 3) :
      |aXp (D.aaC T m) a x| ≤ A * rho := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      aUl T hT rho jD x hx (by simpa only [zero_add] using hbase) a
  simpa only [mul_assoc] using a34 _ x hx (hTm.1 x) (A * rho) (mul_nonneg hA.le jD) hc
theorem jOd
    (g : RiemannianMetric 3 E) (D : aO g)
    {K : Set E} (hK : Qm K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set E), IsOpen U → K ⊆ U →
      ∀ (B : E → Bilin), Qj ℝ ∞ B U → ∀ rho : ℝ, 0 ≤ rho →
      ∀ x ∈ K,
      (∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j (B - g.jd) x‖ ≤ rho) →
      aYV g D (fun y v => B y (v 0) (v 1)) m x ≤ C * rho ^ 2 := by
  classical
  choose A hA aUl using fun j : Fin (m + 1) =>
    xkL D hK 2 j
  let C := 1 + ∑ j : Fin (m + 1), (A j) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro U hU hKU B hB rho jD x hx hbase
  have hg : Qn ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨F, hF, heq⟩ := flp hU (hB.sub hg.contDiffOn) (hKU hx)
  let T : r6 3 E 2 := fun y v => F y (v 0) (v 1)
  have hT : vX T := ebg hF
  have hcoeff (j : ℕ) (hj : j ≤ m) (a : Fin 2 → Fin 3) :
      ‖iteratedFDeriv ℝ j (aXp T a) x‖ ≤ rho := by
    have h1 := norm_iteratedFDeriv_clm_apply_const (hF.contDiffAt (x := x))
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := e (a 0))
    have h2 := norm_iteratedFDeriv_clm_apply_const
      (((hF.contDiffAt (x := x)).clm_apply (contDiffAt_const (c := e (a 0)))))
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := e (a 1))
    simp only [(e).norm_eq_one, one_mul] at h1 h2
    apply (h2.trans h1).trans
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    exact hbase j hj
  have hTeq : ∀ᶠ y in nhds x,
      T y = (fun v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) := by
    filter_upwards [heq] with y hy
    funext v
    change F y (v 0) (v 1) = _
    rw [hy]
    rfl
  have hbound (j : Fin (m + 1)) :
      g.acp (D.aaC (k := 2)
        (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x ≤ A j * rho := by
    have hn : g.acp (D.aaC T j) x =
        g.acp (D.aaC (k := 2)
          (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x := by
      unfold RiemannianMetric.acp
      rw [(eTz D hTeq j).self_of_nhds]
    rw [← hn]
    exact aUl j T hT rho jD x hx (fun l hl a => hcoeff l (by omega) a)
  unfold aYV
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j : Fin (m + 1), (A j * rho) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (by unfold RiemannianMetric.acp; positivity)
        (mul_nonneg (hA j).le jD)).mpr
      exact hbound j
    _ = (∑ j : Fin (m + 1), (A j) ^ 2) * rho ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ C * rho ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg rho)
      dsimp [C]
      linarith
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qc M]
  [Qe E₃ M] [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
noncomputable def aZW (N : d9 g) : RiemannianMetric 3 M :=
  ac3 g (N.connection.aF N.center) N.aiy
noncomputable def cnj (N : d9 g) :
    aO (aZW N) :=
  asA g N.connection
    (N.connection.aF N.center) N.aiy
theorem dpN (N : d9 g) (theta : aZ) (s : ℝ)
    {p : E₃} (hp : p ∈ aL0 N s) (v : E₃) :
    mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p v =
      mfderiv IC (𝓡 3) N.cO (aw9 theta s p)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) theta).symm
          (aDs p) (aDs v),
          ahr v) := by
  have hN := (cSZ N (z := aw9 theta s p)
    ⟨Set.mem_univ _, hp⟩).mdifferentiableAt (by simp)
  have hA := (dcx theta s p).mdifferentiableAt (by simp)
  have hd := congrArg (fun D => D v) (mfderiv_comp p hN hA)
  change mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p v =
    mfderiv IC (𝓡 3) N.cO (aw9 theta s p)
      (mfderiv (𝓡 3) IC (aw9 theta s) p v) at hd
  rw [cJh] at hd
  exact hd
theorem evk (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ aL0 N s) :
    (aZW N).c7 (aku N theta s) p =
      amj (fun z v w => byE N z v w) theta s p := by
  apply cg4
  intro i j
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  rw [jU]
  change N.connection.aF N.center * g.inner (aku N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [dpN N theta s hp, dpN N theta s hp]
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (b1T k)
  simp only [vh, iqN,
    bXy, hP]
  rfl
theorem lLv (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ aL0 N s) :
    ∃ (gE : RiemannianMetric 3 E₃) (_DE : aO gE) (V : Set E₃),
      IsOpen V ∧ p ∈ V ∧ V ⊆ aL0 N s ∧
        ∀ q ∈ V, gE.jd q =
          (aZW N).c7 (aku N theta s) q := by
  apply RiemannianMetric.aIZ (bjo N s) hp
  · intro q hq
    exact ((aZW N).aii
      (a9g N theta s hq)).contDiffWithinAt
  · intro q _ v w
    exact (aZW N).symm (aku N theta s q) _ _
  · intro q hq v hv
    apply (aZW N).pos (aku N theta s q)
    intro hz
    apply hv
    apply (chv N theta s hq).injective
    rw [map_zero]
    exact hz
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u v
namespace PoincareMT.adY
theorem cyk
    {X : Type u} {Y : Type v} [Qc X] [Qc Y]
    [Qe (Qa ℝ (Fin 3)) X]
    [Qe (Qa ℝ (Fin 3)) Y]
    [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y]
    {g : RiemannianMetric 3 X} {h : RiemannianMetric 3 Y}
    (D : aO g) (D' : aO h)
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : Qq (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qb (𝓡 3) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b))
    {x : X} (hx : x ∈ U) (a b : Qb (𝓡 3) x) :
    D.oH x a b = D'.oH (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x a) (mfderiv (𝓡 3) (𝓡 3) f x b) := by
  unfold aO.oH
  rw [D.bdj D' hU hf d7 hx,
    d7 x hx a a, d7 x hx b b, d7 x hx a b]
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xiv (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : (7 / 4 : ℝ) ≤ aGN g₀ (asw g₀ _ y))
    (a b : Qb (𝓡 3) y) :
    (a0X g₀ N j8 C q eta r aaY jh hr).inner y a b =
      (aHK (aHK g₀.metric
        (bcH g₀ C q N.epsilon r)
        (ddo g₀ C q N.epsilon hr).contMDiff
        (cCg g₀ C q N.epsilon r))
        (fun _ => eta / N.connection.aF N.center) contMDiff_const
        (fun _ => div_pos jh aaY)).inner (asw g₀ _ y)
        (mfderiv (𝓡 3) (𝓡 3) (asw g₀ _) y a)
        (mfderiv (𝓡 3) (𝓡 3) (asw g₀ _) y b) := by
  have ha : chH g₀ N y = 0 := lUs hy
  rw [fWI, ha]
  simp only [zero_mul, sub_zero, one_mul, zero_add]
  change bcH g₀ C q N.epsilon r (asw g₀ _ y) *
    (eta / N.connection.aF N.center *
      aGB g₀.metric (asw g₀ _) y a b) =
    eta / N.connection.aF N.center *
      (bcH g₀ C q N.epsilon r (asw g₀ _ y) *
        aGB g₀.metric (asw g₀ _) y a b)
  ring
theorem xiw (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    (ddp : aO (aHK g₀.metric
      (bcH g₀ C q N.epsilon r)
      (ddo g₀ C q N.epsilon hr).contMDiff
      (cCg g₀ C q N.epsilon r)))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : (7 / 4 : ℝ) < aGN g₀ (asw g₀ _ y))
    (hcap : ∀ a b : cZ,
      aO.afl (aHK g₀.metric
        (bcH g₀ C q N.epsilon r)
        (ddo g₀ C q N.epsilon hr).contMDiff
        (cCg g₀ C q N.epsilon r))
        (asw g₀ _ y) a b →
      0 < ddp.oH (asw g₀ _ y) a b)
    (a b : Qb (𝓡 3) y)
    (hpair : aO.afl
      (a0X g₀ N j8 C q eta r aaY jh hr) y a b) :
    0 < D.oH y a b := by
  let cap := aHK g₀.metric (bcH g₀ C q N.epsilon r)
    (ddo g₀ C q N.epsilon hr).contMDiff
    (cCg g₀ C q N.epsilon r)
  let c := eta / N.connection.aF N.center
  have hc : 0 < c := div_pos jh aaY
  let lUQ := aHK cap (fun _ => c) contMDiff_const (fun _ => hc)
  obtain ⟨pDa⟩ := c7v lUQ
  let i := asw.{u} g₀ (apN g₀ N.epsilon)
  let U : Set (azR.{u} g₀ (apN g₀ N.epsilon)) :=
    {z | (7 / 4 : ℝ) < aGN g₀ (i z)}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((fmF g₀).comp
      (cbZ g₀ _).continuous)
  have d7 : ∀ z ∈ U, ∀ v w : Qb (𝓡 3) z,
      (a0X g₀ N j8 C q eta r aaY jh hr).inner z v w =
        lUQ.inner (i z)
          (mfderiv (𝓡 3) (𝓡 3) i z v) (mfderiv (𝓡 3) (𝓡 3) i z w) := by
    intro z hz v w
    exact xiv g₀ N j8 C q eta r aaY jh hr hz.le v w
  have aT8 : aO.afl lUQ (i y)
      (mfderiv (𝓡 3) (𝓡 3) i y a) (mfderiv (𝓡 3) (𝓡 3) i y b) := by
    unfold aO.afl at hpair ⊢
    rw [← d7 y hy a a, ← d7 y hy b b, ← d7 y hy a b]
    exact hpair
  rw [cyk D pDa hU
    (cbZ g₀ _).contMDiffOn d7 hy]
  exact xix ddp hc pDa (i y) hcap _ _ aT8
theorem xgh (g₀ : k5) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ g₀.s9.radius ∧
      ∃ q0 : ℝ, 100 * (g₀.s9.radius + 4) ^ 2 < q0 ∧
        ∀ q : ℝ, q0 ≤ q → ∀ C : ℝ, 0 < C → ∃ delta : ℝ, 0 < delta ∧
          ∀ (M : Type u) [Qc M]
            [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
            (g : RiemannianMetric 3 M) (N : d9 g)
            (j8 : aoH g₀ < N.epsilon⁻¹) (eta : ℝ)
            (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta),
          N.epsilon ≤ delta →
          ∀ (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
            (y : azR.{u} g₀ (apN g₀ N.epsilon)),
          acJ g₀ ‖asw g₀ _ y‖ ≤
            g₀.s9.radius + 2 →
          ∀ a b : Qb (𝓡 3) y,
          aO.afl
            (a0X g₀ N j8 C q eta r aaY jh hr) y a b →
          0 < D.oH y a b := by
  obtain ⟨r, hr, hrA, q0, hq0, oq⟩ := xiz g₀
  refine ⟨r, hr, hrA, q0, hq0, ?_⟩
  intro q hq C hC
  obtain ⟨delta, hdelta, mo⟩ := oq q hq C hC
  refine ⟨delta, hdelta, ?_⟩
  intro M _ _ _ g N j8 eta aaY jh hepsilon D y hy a b hpair
  obtain ⟨ddp⟩ := c7v (aHK g₀.metric
    (bcH g₀ C q N.epsilon r)
    (ddo g₀ C q N.epsilon hr).contMDiff
    (cCg g₀ C q N.epsilon r))
  have ju : (7 / 4 : ℝ) <
      aGN g₀ (asw g₀ _ y) := by
    unfold aGN
    linarith only [hy]
  exact xiw g₀ N j8 C q eta r aaY jh hr D ddp
    ju (mo N.epsilon N.epsilon_pos hepsilon ddp _ (by linarith only [hy]))
    a b hpair
section Profile
variable {n : ℕ} {X : Type v} [Qc X]
  [Qe (Qa ℝ (Fin n)) X] [Qf (𝓡 n) ∞ X]
  {h : RiemannianMetric n X}
omit [Qf (𝓡 n) ∞ X] in
theorem jSC {F s : X → ℝ} {phi : ℝ → ℝ} {x : X}
    (jw : Ql ℝ phi (s x))
    (hs : Qs (𝓡 n) 𝓘(ℝ, ℝ) s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) F x a = deriv phi (s x) * mvfderiv (𝓡 n) s x a := by
  have hd : mvfderiv (𝓡 n) F x = mvfderiv (𝓡 n) (phi ∘ s) x := heq.mfderiv_eq
  rw [hd, mvfderiv_comp_apply x jw.mdifferentiableAt hs a]
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  exact fderiv_eq_deriv_mul (𝕜 := ℝ)
theorem jSb (D : aO h)
    {F s : X → ℝ} {phi : ℝ → ℝ} {x : X}
    (jw : Ql ℝ phi (s x))
    (hs : Qs (𝓡 n) 𝓘(ℝ, ℝ) s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) :
    D.gradient F x = deriv phi (s x) • D.gradient s x := by
  apply (h.akx x).injective
  ext a
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  exact jSC jw hs heq a
theorem jSa (D : aO h)
    {F s : X → ℝ} {phi : ℝ → ℝ} {x : X}
    (jw : Qn ℝ ∞ phi) (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a b : Qb (𝓡 n) x) :
    D.k8 F x a b = deriv phi (s x) * D.k8 s x a b +
      deriv (deriv phi) (s x) * mvfderiv (𝓡 n) s x a * mvfderiv (𝓡 n) s x b := by
  have c9o : Qn ℝ ∞ (deriv phi) := (contDiff_infty_iff_deriv.mp jw).2
  have hsd := hs.mdifferentiableAt (by simp)
  have hFs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ F x :=
    (jw.contMDiff.contMDiffAt.comp x hs).congr_of_eventuallyEq heq
  let c : X → ℝ := fun y => deriv phi (s y)
  have hc : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ c x :=
    c9o.contMDiff.contMDiffAt.comp x hs
  have hs1 := (contMDiffAt_iff_contMDiffAt_nhds
    (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hs.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have oR : D.gradient F =ᶠ[nhds x] c • D.gradient s := by
    filter_upwards [hs1, heq.eventually_nhds] with y hsy fJ7
    exact jSb D (jw.differentiable (by simp) (s y))
      (hsy.mdifferentiableAt (by simp)) fJ7
  have hconn := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hFs).mdifferentiableAt (by simp))
    ((hc.smul_section (D.aH7 hs)).mdifferentiableAt (by simp))
    (by simp) oR
  rw [D.aHf hFs, hconn,
    D.connection.isCovariantDerivativeOnUniv.leibniz
      ((D.aH7 hs).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul]
  rw [← D.aHf hs, D.aha,
    jSC (F := c) (c9o.differentiable (by simp) (s x)) hsd
      (Filter.EventuallyEq.rfl)]
theorem lUc
    (h : RiemannianMetric n X) (D : aO h)
    (F : X → ℝ) (hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK h (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : X → ℝ) (phi : ℝ → ℝ) (jw : Qn ℝ ∞ phi) (x : X)
    (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a b : Qb (𝓡 n) x)
    (haa : h.inner x a a = 1) (hbb : h.inner x b b = 1) (hab : h.inner x a b = 0) :
    D'.oH x a b = Real.exp (2 * phi (s x)) *
      (D.oH x a b +
        deriv phi (s x) * (D.k8 s x a a + D.k8 s x b b) +
        (deriv (deriv phi) (s x) + (deriv phi (s x)) ^ 2) *
          ((mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2) -
        (deriv phi (s x)) ^ 2 * h.inner x (D.gradient s x) (D.gradient s x)) := by
  have hpd := jw.differentiable (by simp) (s x)
  have hsd := hs.mdifferentiableAt (by simp)
  rw [gm2 h D F hF D' x a b haa hbb hab,
    heq.self_of_nhds, jSa D jw hs heq a a,
    jSa D jw hs heq b b,
    jSC hpd hsd heq a,
    jSC hpd hsd heq b,
    jSb D hpd hsd heq]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem lT9
    (h : RiemannianMetric n X) (D : aO h)
    (F : X → ℝ) (hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK h (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : X → ℝ) (phi : ℝ → ℝ) (jw : Qn ℝ ∞ phi) (x : X)
    (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a b : Qb (𝓡 n) x)
    (haa : h.inner x a a = 1) (hbb : h.inner x b b = 1) (hab : h.inner x a b = 0)
    (B G : ℝ) (hp : 0 ≤ deriv phi (s x))
    (hHa : -B ≤ D.k8 s x a a) (hHb : -B ≤ D.k8 s x b b)
    (hG : h.inner x (D.gradient s x) (D.gradient s x) ≤ G) :
    Real.exp (2 * phi (s x)) *
      (D.oH x a b + deriv (deriv phi) (s x) *
        ((mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2) -
        2 * B * deriv phi (s x) - G * (deriv phi (s x)) ^ 2) ≤
      D'.oH x a b := by
  rw [lUc h D F hF D' s phi jw x hs heq
    a b haa hbb hab]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hH := mul_le_mul_of_nonneg_left (add_le_add hHa hHb) hp
  have hN := mul_le_mul_of_nonneg_left hG (sq_nonneg (deriv phi (s x)))
  have hA := mul_nonneg (sq_nonneg (deriv phi (s x)))
    (add_nonneg (sq_nonneg (mvfderiv (𝓡 n) s x a)) (sq_nonneg (mvfderiv (𝓡 n) s x b)))
  nlinarith only [hH, hN, hA]
theorem xgJ
    (h : RiemannianMetric n X) (D : aO h)
    (F : X → ℝ) (hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK h (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : X → ℝ) (phi : ℝ → ℝ) (jw : Qn ℝ ∞ phi) (x : X)
    (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a b : Qb (𝓡 n) x)
    (haa : h.inner x a a = 1) (hbb : h.inner x b b = 1) (hab : h.inner x a b = 0)
    (B kappa xi : ℝ) (hp : 0 ≤ deriv phi (s x)) (ht : 0 ≤ deriv (deriv phi) (s x))
    (hHa : -B ≤ D.k8 s x a a) (hHb : -B ≤ D.k8 s x b b)
    (hG : h.inner x (D.gradient s x) (D.gradient s x) ≤ 2)
    (zL : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤
      deriv (deriv phi) (s x) / 4)
    (o8 : (mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2 < 1 / 2 →
      kappa ≤ D.oH x a b)
    (cQ : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤ kappa)
    (hxi : 0 ≤ xi) (hK : -xi ≤ D.oH x a b)
    (dyH : 2 * xi * phi (s x) ≤ deriv (deriv phi) (s x) / 4) :
    -xi ≤ D'.oH x a b := by
  let f := phi (s x)
  let p := deriv phi (s x)
  let t := deriv (deriv phi) (s x)
  let A := (mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2
  let K := D.oH x a b
  have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hL := lT9 h D F hF D' s phi
    jw x hs heq a b haa hbb hab B 2 hp hHa hHb hG
  change Real.exp (2 * f) * (K + t * A - 2 * B * p - 2 * p ^ 2) ≤
    D'.oH x a b at hL
  change 0 ≤ t at ht
  change 2 * B * p + 2 * p ^ 2 ≤ t / 4 at zL
  change 2 * B * p + 2 * p ^ 2 ≤ kappa at cQ
  change 2 * xi * f ≤ t / 4 at dyH
  by_cases hA : 1 / 2 ≤ A
  · have bsp : K + t / 4 ≤ K + t * A - 2 * B * p - 2 * p ^ 2 := by
      have hta := mul_le_mul_of_nonneg_left hA ht
      nlinarith only [hta, zL]
    have abH := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (2 * f)) hxi
    have hcomp : -xi * Real.exp (-(2 * f)) ≤ -xi + t / 4 := by
      nlinarith only [abH, dyH]
    have hcancel : Real.exp (2 * f) * Real.exp (-(2 * f)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      -xi = -xi * (Real.exp (2 * f) * Real.exp (-(2 * f))) := by rw [hcancel, mul_one]
      _ = Real.exp (2 * f) * (-xi * Real.exp (-(2 * f))) := by ring
      _ ≤ Real.exp (2 * f) * (-xi + t / 4) :=
        mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
      _ ≤ Real.exp (2 * f) * (K + t / 4) :=
        mul_le_mul_of_nonneg_left (by dsimp [K]; linarith only [hK]) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * f) * (K + t * A - 2 * B * p - 2 * p ^ 2) :=
        mul_le_mul_of_nonneg_left bsp (Real.exp_pos _).le
      _ ≤ D'.oH x a b := hL
  · have hbase : kappa ≤ K := o8 (lt_of_not_ge hA)
    have a3X : 0 ≤ K + t * A - 2 * B * p - 2 * p ^ 2 := by
      nlinarith only [hbase, cQ, mul_nonneg ht hA0]
    exact (neg_nonpos.mpr hxi).trans ((mul_nonneg (Real.exp_pos _).le a3X).trans hL)
theorem xgK
    (h : RiemannianMetric n X) (D : aO h)
    (F : X → ℝ) (hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK h (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : X → ℝ) (phi : ℝ → ℝ) (jw : Qn ℝ ∞ phi) (x : X)
    (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) (a b : Qb (𝓡 n) x)
    (haa : h.inner x a a = 1) (hbb : h.inner x b b = 1) (hab : h.inner x a b = 0)
    (B kappa : ℝ) (hp : 0 ≤ deriv phi (s x)) (ht : 0 ≤ deriv (deriv phi) (s x))
    (hHa : -B ≤ D.k8 s x a a) (hHb : -B ≤ D.k8 s x b b)
    (hG : h.inner x (D.gradient s x) (D.gradient s x) ≤ 2)
    (zL : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤
      deriv (deriv phi) (s x) / 4)
    (o8 : (mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2 < 1 / 2 →
      kappa ≤ D.oH x a b)
    (cQ : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 < kappa)
    (hK : 0 < D.oH x a b) :
    0 < D'.oH x a b := by
  let p := deriv phi (s x)
  let t := deriv (deriv phi) (s x)
  let A := (mvfderiv (𝓡 n) s x a) ^ 2 + (mvfderiv (𝓡 n) s x b) ^ 2
  let K := D.oH x a b
  have hL := lT9 h D F hF D' s phi
    jw x hs heq a b haa hbb hab B 2 hp hHa hHb hG
  change Real.exp (2 * phi (s x)) * (K + t * A - 2 * B * p - 2 * p ^ 2) ≤
    D'.oH x a b at hL
  change 0 ≤ t at ht
  change 0 < K at hK
  change 2 * B * p + 2 * p ^ 2 ≤ t / 4 at zL
  change 2 * B * p + 2 * p ^ 2 < kappa at cQ
  have a3X : 0 < K + t * A - 2 * B * p - 2 * p ^ 2 := by
    by_cases hA : 1 / 2 ≤ A
    · have hta := mul_le_mul_of_nonneg_left hA ht
      nlinarith only [hta, zL, hK, ht]
    · have hbase : kappa ≤ K := o8 (lt_of_not_ge hA)
      have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith only [hbase, cQ, mul_nonneg ht hA0]
  exact (mul_pos (Real.exp_pos _) a3X).trans_le hL
theorem xiA
    (h : RiemannianMetric n X) (D : aO h)
    (F : X → ℝ) (hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK h (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : X → ℝ) (C epsilon : ℝ) {q : ℝ} (hq : 0 < q) (x : X)
    (hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => aPf C q epsilon (s y)) (hx : s x ≤ 0)
    (a b : Qb (𝓡 n) x)
    (haa : h.inner x a a = 1) (hbb : h.inner x b b = 1) (hab : h.inner x a b = 0) :
    D'.oH x a b = D.oH x a b := by
  have hz : aPf C q epsilon (s x) = 0 := lUn hq hx
  have hd : deriv (aPf C q epsilon) (s x) = 0 := by
    rw [gGR hq, hz, mul_zero]
  have hdd : deriv (deriv (aPf C q epsilon)) (s x) = 0 := by
    rw [jR8 hq, hz, mul_zero]
  rw [lUc h D F hF D' s
    (aPf C q epsilon) (gGS C q epsilon) x hs heq a b haa hbb hab]
  simp only [hz, hd, hdd, mul_zero, Real.exp_zero, zero_mul, add_zero,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul]
end Profile
theorem pCb (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) (hrA : r ≤ g₀.s9.radius)
    {x : cZ} (hx : aGN g₀ x ≤ 2) :
    dEN g₀ C q epsilon r x =
      aPf C q epsilon (aGN g₀ x) := by
  unfold dEN
  rw [pDb g₀ C q epsilon hr hrA hx]
  simp only [aAf, Real.log_exp]
  ring
theorem pDc (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀ (asw g₀ _ y) ≤ 0)
    (a b : Qb (𝓡 3) y)
    (hpair : aO.afl
      (a0X g₀ N j8 C q eta r aaY jh hr) y a b) :
    D.oH y a b = N.connection.oH
      (aHX g₀ N y)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y a)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y b) := by
  let i := asw.{u} g₀ (apN g₀ N.epsilon)
  let s := aGN g₀ ∘ i
  let E := dEN g₀ C q N.epsilon r ∘ i
  let H := a0X g₀ N j8 C q eta r aaY jh hr
  have hE : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ E :=
    (jSh g₀ C q N.epsilon hr).contMDiff.comp
      (cbZ g₀ _)
  let J := aHK H (fun z => Real.exp (-2 * (-E z)))
    (be1 hE.neg) (fun _ => Real.exp_pos _)
  obtain ⟨DJ⟩ := c7v J
  let U : Set (azR.{u} g₀ (apN g₀ N.epsilon)) := {z | s z < 1}
  have hU : IsOpen U := isOpen_lt
    ((fmF g₀).comp
      (cbZ g₀ _).continuous) continuous_const
  have hyU : y ∈ U := lt_of_le_of_lt hy (by norm_num)
  have hne : ∀ z ∈ U, i z ≠ 0 := by
    intro z hz hzero
    change aGN g₀ (i z) < 1 at hz
    rw [hzero, fWG] at hz
    linarith [g₀.s9.radius_pos]
  have hcancel (z : azR.{u} g₀ (apN g₀ N.epsilon)) :
      Real.exp (-2 * (-E z)) * eb7 g₀ N C q r z = 1 := by
    change Real.exp (-2 * (-E z)) * bcH g₀ C q N.epsilon r (i z) = 1
    rw [← jSi g₀ C q N.epsilon r (i z)]
    change Real.exp (-2 * (-E z)) * Real.exp (-2 * E z) = 1
    rw [← Real.exp_add, show -2 * (-E z) + -2 * E z = 0 by ring, Real.exp_zero]
  have d7 : ∀ z ∈ U, ∀ v w : Qb (𝓡 3) z,
      J.inner z v w = g.inner (aHX g₀ N z)
        (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) z v)
        (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) z w) := by
    intro z hz v w
    change s z < 1 at hz
    have aiL : chH g₀ N z = 1 :=
      lUm (by change s z ≤ 5 / 4; linarith only [hz])
    change Real.exp (-2 * (-E z)) * H.inner z v w = _
    rw [fWI, aiL]
    simp only [one_mul, sub_self, zero_mul, add_zero]
    rw [← mul_assoc, hcancel, one_mul, bEG]
  have hs : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ s y :=
    (eb6 g₀ (hne y hyU)).contMDiffAt.comp y
      (cbZ g₀ _ y)
  have heq : (fun z => -E z) =ᶠ[nhds y]
      fun z => aPf (-C) q N.epsilon (s z) := by
    filter_upwards [hU.mem_nhds hyU] with z hz
    change s z < 1 at hz
    change -dEN g₀ C q N.epsilon r (i z) =
      aPf (-C) q N.epsilon (aGN g₀ (i z))
    rw [pCb g₀ C q N.epsilon hr hrA
      (by change s z ≤ 2; linarith only [hz])]
    simp only [aPf, neg_mul]
  have hflat := xiA H D
    (fun z => -E z) hE.neg DJ s (-C) N.epsilon hq y hs heq hy a b
    hpair.1 hpair.2.1 hpair.2.2
  rw [← hflat]
  exact cyk DJ N.connection hU
    (fun z hz => (dUw g₀ N j8 (hne z hz)).contMDiffWithinAt)
    d7 hyU a b
theorem xgn (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    (mo : ∀ x ∈ N.carrier, ∀ a b : Qb (𝓡 3) x,
      aO.afl g x a b → 0 < N.connection.oH x a b)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀ (asw g₀ _ y) ≤ 0)
    (a b : Qb (𝓡 3) y)
    (hpair : aO.afl
      (a0X g₀ N j8 C q eta r aaY jh hr) y a b) :
    0 < D.oH y a b := by
  have hm (v w : Qb (𝓡 3) y) :=
    lUR g₀ N j8 C q eta r aaY jh hr hq hrA hy v w
  have aT8 : aO.afl g (aHX g₀ N y)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y a)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y b) := by
    unfold aO.afl at hpair ⊢
    simp only [bEG] at hm
    rw [← hm a a, ← hm b b, ← hm a b]
    exact hpair
  rw [pDc g₀ N j8 C q eta r aaY jh hr hq hrA D hy
    a b hpair]
  exact mo _ (dUv g₀ N j8 y) _ _ aT8
theorem xiB (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀ (asw g₀ _ y) ≤ 0) :
    D.a1j y =
      N.connection.a1j (aHX g₀ N y) := by
  let H := a0X g₀ N j8 C q eta r aaY jh hr
  let L := mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y
  have hm (a b : Qb (𝓡 3) y) :
      H.inner y a b = g.inner (aHX g₀ N y) (L a) (L b) :=
    lUR g₀ N j8 C q eta r aaY jh hr hq hrA hy a b
  have hp (a b : Qb (𝓡 3) y) :
      aO.afl H y a b ↔
        aO.afl g (aHX g₀ N y) (L a) (L b) := by
    unfold aO.afl
    rw [hm, hm, hm]
  have hK (a b : Qb (𝓡 3) y)
      (hab : aO.afl H y a b) :
      D.jW y a b a b = N.connection.jW
        (aHX g₀ N y) (L a) (L b) (L a) (L b) := by
    have hab' := (hp a b).mp hab
    have hsec := pDc g₀ N j8 C q eta r
      aaY jh hr hq hrA D hy a b hab
    dsimp only [H, L] at hab hab' ⊢
    simpa only [aO.oH, hab.1, hab.2.1, hab.2.2,
      hab'.1, hab'.2.1, hab'.2.2, one_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, div_one] using hsec
  have hne : asw g₀ (apN g₀ N.epsilon) y ≠ 0 := by
    intro hz
    rw [hz, fWG] at hy
    linarith [g₀.s9.radius_pos]
  have hsurj : Function.Surjective L :=
    (lUh g₀ N j8 hne).2
  unfold aO.a1j
  congr 1
  ext k
  constructor
  · rintro ⟨a, b, hab, hk⟩
    exact ⟨L a, L b, (hp a b).mp hab, hk.trans (hK a b hab)⟩
  · rintro ⟨a, b, hab, hk⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    have hab' := (hp a' b').mpr hab
    exact ⟨a', b', hab', hk.trans (hK a' b' hab').symm⟩
theorem pBP (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀ (asw g₀ _ y) ≤ 0) :
    D.agn y =
      N.connection.agn (aHX g₀ N y) := by
  unfold aO.agn
  rw [xiB g₀ N j8 C q eta r aaY jh hr hq hrA D hy]
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 8
open Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
private theorem dFy
    {E F α : Type*} [Qd E] [Qk ℝ E]
    [Qd F] [Qk ℝ F] {l : Filter α}
    {A : α → E →L[ℝ] F} {A₀ : E →L[ℝ] F} {v : α → E} {v₀ : E}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a => A a (v a)) l (𝓝 (A₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto _).comp
    (hA.prodMk_nhds hv)
private theorem xZC
    {E α : Type*} [Qd E] [Qk ℝ E] {l : Filter α}
    {A : α → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    {A₀ : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {v : α → E} {v₀ : E}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) (u : E) :
    Tendsto (fun a => asL (A a) u (v a)) l
      (𝓝 (asL A₀ u v₀)) := by
  have aCw : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
  have gn0 : Continuous (fun B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous
  have h : Continuous (fun p : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E =>
      asL p.1 u p.2) := by
    unfold asL
    fun_prop
  exact Filter.Tendsto.comp
    (g := fun p : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × E =>
      asL p.1 u p.2)
    (f := fun a => (A a, v a)) (h.tendsto (A₀, v₀)) (hA.prodMk_nhds hv)
theorem xZw
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    {fseq : α → Qa ℝ (Fin n) → ℝ}
    {f : Qa ℝ (Fin n) → ℝ} (x : Qa ℝ (Fin n))
    (gxF : ∀ a, Qh ℝ ∞ (fseq a) x) (hf : Qh ℝ ∞ f x)
    (d7 : Tendsto (fun a => (aa1 a).jd x) l
      (𝓝 (g.jd x)))
    (aMg : Tendsto (fun a => fderiv ℝ (aa1 a).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (fO : Tendsto (fun a => fderiv ℝ (fseq a) x) l (𝓝 (fderiv ℝ f x)))
    (kJ : Tendsto (fun a => fderiv ℝ (fderiv ℝ (fseq a)) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ f) x))) :
    Tendsto (fun a => (aiq a).laplacian (fseq a) x) l (𝓝 (D.laplacian f x)) := by
  let E := Qa ℝ (Fin n)
  have hinv : Tendsto (fun a => ((aa1 a).inner x).inverse) l
      (𝓝 (g.inner x).inverse) :=
    ((g.akx x).contDiffAt_map_inverse (n := ∞)).continuousAt.tendsto.comp d7
  have ays (i : Fin n) : Tendsto
      (fun a => ((aa1 a).inner x).inverse (EuclideanSpace.proj i)) l
      (𝓝 ((g.inner x).inverse (EuclideanSpace.proj i))) :=
    dFy (E := E →L[ℝ] ℝ) (F := E) hinv tendsto_const_nhds
  have n9Q (i : Fin n) :
      Tendsto (fun a => abq.aaZ
        (aa1 a).jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
          (((aa1 a).inner x).inverse (EuclideanSpace.proj i))) l
        (𝓝 (abq.aaZ g.jd x
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          ((g.inner x).inverse (EuclideanSpace.proj i)))) := by
    simp only [abq.cem, ajp]
    have hK : Tendsto (fun a => asL
        (fderiv ℝ (aa1 a).jd x)
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (((aa1 a).inner x).inverse (EuclideanSpace.proj i))) l
      (𝓝 (asL (fderiv ℝ g.jd x)
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.inner x).inverse (EuclideanSpace.proj i)))) :=
      xZC aMg (ays i) _
    exact dFy (E := E →L[ℝ] ℝ) (F := E) hinv hK
  have aCM := tendsto_finsetSum Finset.univ fun i _ =>
    dFy (dFy kJ (tendsto_const_nhds
      (x := EuclideanSpace.basisFun (Fin n) ℝ i))) (ays i)
  have aeS := dFy fO
    (tendsto_finsetSum Finset.univ fun i _ => n9Q i)
  simpa only [ens _ hf,
    ens _ (gxF _)] using aCM.sub aeS
end PoincareMT.aO
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aho.byV
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n k : ℕ} {ι : Type*} {l : Filter ι}
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem x2r
    {A : ι → ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Qa ℝ (Fin n)) ℝ}
    (hA : ∀ v, Tendsto (fun i => A i v) l (𝓝 0)) :
    Tendsto A l (𝓝 0) := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  apply squeeze_zero_norm (a := fun i =>
    Real.sqrt (∑ a : Fin k → Fin n, (A i (fun r => b (a r))) ^ 2))
  · intro i
    apply ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    exact fFe
      (A i).toMultilinearMap b v
  · have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin n))
      (fun a _ => (hA (fun r => b (a r))).pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hsum
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum
theorem l5d
    {T : ι → r6 n (Qa ℝ (Fin n)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin n))
    (h : Tendsto (fun i => g.acp (T i) x) l (𝓝 0))
    (v : Fin k → Qa ℝ (Fin n)) :
    Tendsto (fun i => T i x v) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun i =>
    g.acp (T i) x * ∏ r, g.cV x (v r))
  · intro i
    obtain ⟨A, hA⟩ := (hT i).1 x
    exact bSa g (T i) x A hA v
  · simpa using h.mul_const (∏ r, g.cV x (v r))
private theorem pS3
    {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T) (x : Qa ℝ (Fin n))
    (v : Fin k → Qa ℝ (Fin n)) :
    Qh ℝ ∞ (fun y => T y v) x := by
  have h := (aei.evaluation v).contDiff.contDiffAt.comp x
    (aO.dx8 hT
      (0 : EuclideanSpace ℝ (Fin n)) (by simp : x ∈
        (extChartAt (𝓡 n) (0 : Qa ℝ (Fin n))).target))
  simpa only [Function.comp_def, aei.gqF,
    aO.cYG,
    aO.dNm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using h
theorem l5e
    (D : aO g)
    {T : ι → r6 n (Qa ℝ (Fin n)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => g.acp (T i) x) l (𝓝 0))
    (hone : Tendsto (fun i => g.acp
      (D.j7 (T i)) x) l (𝓝 0))
    (V : Fin k → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hV : ∀ j, Ql ℝ (V j) x)
    (a : Qa ℝ (Fin n)) :
    Tendsto (fun i => fderiv ℝ (fun y => T i y (fun j => V j y)) x a)
      l (𝓝 0) := by
  classical
  have fO := l5d
    (fun i => D.a3P (hT i)) x hone
    (Fin.cons a (fun j => V j x))
  have hsum := tendsto_finsetSum Finset.univ (fun j _ =>
    l5d hT x hzero
      (Function.update (fun r => V r x) j
        (ah8.afs g id (V j) a x)))
  have heq (i : ι) := D.dNo
    (hT i) (q := id) (p := x) differentiableAt_id hV a
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] at heq
  simp_rw [heq]
  simpa using fO.add hsum
private theorem x2s
    {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T) (x : Qa ℝ (Fin n))
    (V : Fin k → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hV : ∀ j, Ql ℝ (V j) x) :
    Ql ℝ (fun y => T y (fun j => V j y)) x := by
  let S := fun y => aO.c75 hT
    (0 : Qa ℝ (Fin n)) y
  have hS : Ql ℝ S x := by
    have h := aO.dx8 hT
      (0 : EuclideanSpace ℝ (Fin n)) (by simp : x ∈
        (extChartAt (𝓡 n) (0 : Qa ℝ (Fin n))).target)
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using h.differentiableAt (by simp)
  have hC := (aei.eJm
    (E := Qa ℝ (Fin n)) (k := k)).hasFDerivAt.comp x hS.hasFDerivAt
  have h := (hC.continuousMultilinearMap_apply (fun j => (hV j).hasFDerivAt)).differentiableAt
  simpa only [Function.comp_apply, aei.fE9, S,
    aO.cYG,
    aO.dNm] using h
theorem x2t
    (D : aO g)
    {T : ι → r6 n (Qa ℝ (Fin n)) k}
    (hT : ∀ i, vX (T i))
    (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 2 → Tendsto (fun i =>
      g.acp (D.aaC (T i) r) x) l (𝓝 0))
    (r : ℕ) (hr : r ≤ 2) (v : Fin k → Qa ℝ (Fin n)) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun y => T i y v) x) l (𝓝 0) := by
  classical
  have hzero := qO 0 (by omega)
  have hone := qO 1 (by omega)
  have htwo := qO 2 (by omega)
  change Tendsto (fun i => g.acp (T i) x) l (𝓝 0) at hzero
  change Tendsto (fun i => g.acp (D.j7 (T i)) x)
    l (𝓝 0) at hone
  change Tendsto (fun i => g.acp
    (D.j7 (D.j7 (T i))) x)
    l (𝓝 0) at htwo
  apply x2r
  intro w
  interval_cases r
  · simpa only [iteratedFDeriv_zero_apply] using l5d hT x hzero v
  · simpa only [iteratedFDeriv_one_apply] using
      l5e D hT x hzero hone
        (fun j _ => v j) (fun _ => differentiableAt_const _) (w 0)
  · let a := w 0
    let b := w 1
    let Γ := abq.aaZ g.jd
    let W := fun j : Fin k => fun s : Fin k =>
      fun y : Qa ℝ (Fin n) => Function.update v j (Γ y b (v j)) s
    have hΓ : Qn ℝ ∞ Γ := contDiff_iff_contDiffAt.mpr fun y =>
      abq.aOg
        (g.afL y) (g.akx y)
    have hW (j s : Fin k) : Ql ℝ (W j s) x := by
      by_cases hsj : s = j
      · subst s
        simpa only [W, Function.update_self] using
          ((hΓ.contDiffAt.clm_apply contDiffAt_const).clm_apply
            contDiffAt_const).differentiableAt (by simp)
      · simpa only [W, Function.update_of_ne hsj] using
          (differentiableAt_const (v s) : Ql ℝ (fun _ => v s) x)
    have heq (i : ι) :
        (fun y => fderiv ℝ (fun z => T i z v) y b) =
          fun y => D.j7 (T i) y (Fin.cons b v) +
            ∑ j : Fin k, T i y (fun s => W j s y) := by
      funext y
      have h := D.dNo (hT i)
        (q := id) (p := y) differentiableAt_id
        (V := fun j _ => v j) (fun _ => differentiableAt_const _) b
      simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply,
        aO.c76,
        ah8.bp4, fderiv_const_apply,
        zero_apply, zero_add, W, Γ] using h
    have ca0 (i : ι) : Ql ℝ
        (fun y => D.j7 (T i) y (Fin.cons b v)) x :=
      (pS3 (D.a3P (hT i))
        x (Fin.cons b v)).differentiableAt (by simp)
    have eIn (i : ι) (j : Fin k) :
        Ql ℝ (fun y => T i y (fun s => W j s y)) x :=
      x2s (hT i) x (W j) (hW j)
    have fO := l5e (k := k + 1) D
      (T := fun i => D.j7 (T i))
      (fun i => D.a3P (hT i)) x hone htwo
      (fun j _ => (Fin.cons b v : Fin (k + 1) → Qa ℝ (Fin n)) j)
      (by intro j; exact differentiableAt_const _) a
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun j _ =>
      l5e D hT x hzero hone (W j) (hW j) a)
    have kJ (i : ι) :
        iteratedFDeriv ℝ 2 (fun y => T i y v) x w =
          fderiv ℝ (fun y => D.j7 (T i) y
            (Fin.cons b v)) x a +
          ∑ j : Fin k, fderiv ℝ (fun y => T i y (fun s => W j s y)) x a := by
      have hd : Ql ℝ (iteratedFDeriv ℝ 1 (fun y => T i y v)) x :=
        ((pS3 (hT i) x v).iteratedFDeriv_right
          (m := ∞) (by simp)).differentiableAt (by simp)
      rw [hd.iteratedFDeriv_succ_apply_left' (m := w)]
      simp only [iteratedFDeriv_one_apply]
      change fderiv ℝ (fun y => fderiv ℝ (fun z => T i z v) y b) x a = _
      rw [heq, fderiv_fun_add (ca0 i) (DifferentiableAt.fun_sum
        (fun j _ => eIn i j)), fderiv_fun_sum (fun j _ => eIn i j)]
      simp only [add_apply, sum_apply]
    simp_rw [kJ]
    simpa using fO.add hsum
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aho.byV
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem x1M (D : aO g) {k : ℕ}
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T) (m : ℕ) :
    D.aaC (fun x v => S x v + T x v) m =
      fun x v => D.aaC S m x v +
        D.aaC T m x v := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [aO.aaC, ih]
      exact D.crw
        (D.bdw hS m)
        (D.bdw hT m)
theorem x1N {k : ℕ} (S T : r6 n M k) (x : M) :
    (g.acp (fun y v => S y v + T y v) x) ^ 2 ≤
      2 * (g.acp S x) ^ 2 + 2 * (g.acp T x) ^ 2 := by
  classical
  unfold RiemannianMetric.acp
  simp only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ ∑ a : Fin k → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        (2 * (S x (fun i => g.orthonormalBasis x (a i))) ^ 2 +
          2 * (T x (fun i => g.orthonormalBasis x (a i))) ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      nlinarith [sq_nonneg (S x (fun i => g.orthonormalBasis x (a i)) -
        T x (fun i => g.orthonormalBasis x (a i)))]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
theorem x1x (D : aO g) {k : ℕ}
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T) (m : ℕ) (x : M) :
    (∑ j ∈ Finset.range (m + 1),
      (g.acp (D.aaC (fun y v => S y v + T y v) j) x) ^ 2) ≤
      2 * (∑ j ∈ Finset.range (m + 1),
        (g.acp (D.aaC S j) x) ^ 2) +
      2 * (∑ j ∈ Finset.range (m + 1),
        (g.acp (D.aaC T j) x) ^ 2) := by
  simp_rw [x1M D hS hT]
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1),
        (2 * (g.acp (D.aaC S j) x) ^ 2 +
          2 * (g.acp (D.aaC T j) x) ^ 2) :=
      Finset.sum_le_sum (fun j _ => x1N _ _ x)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
end PoincareMT.aho.byV
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem lNB :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ), t ∈ Ico 0 1 → ∀ (p : aoG e) (x : cZ),
      x ∈ aoG e →
      (((ebF e).metric t).c7
        (extChartAt (𝓡 3) p).symm) x = bJt e t x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t ht p x hx
  rw [RiemannianMetric.dx3 (aoG e)
    (aj6 e) _ p ⟨x, hx⟩]
  ext u v
  change (ebG e t).inner ⟨x, hx⟩ u v = bJt e t x u v
  rw [gFW, bTV, if_pos ht]
theorem lNA :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ), t ∈ Ico 0 1 → ∀ (p : aoG e) (j : ℕ) (x : cZ),
      x ∈ aoG e →
      iteratedFDeriv ℝ j (((ebF e).metric t).c7
        (extChartAt (𝓡 3) p).symm) x = iteratedFDeriv ℝ j (bJt e t) x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t ht p j x hx
  have heq : ((ebF e).metric t).c7
      (extChartAt (𝓡 3) p).symm =ᶠ[𝓝 x] bJt e t := by
    filter_upwards [(aj6 e).mem_nhds hx] with y hy
    exact lNB e t ht p y hy
  exact (heq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
theorem lNz {T : ℝ} (hT : T < 1)
    {K : Set cZ} (hK : IsCompact K) (m : ℕ) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∃ a M : ℝ, 0 < a ∧ 1 ≤ M ∧ ∀ t ∈ Icc 0 T,
      ∀ (p : aoG e) (x : cZ), x ∈ K → x ∈ aoG e →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j (((ebF e).metric t).c7
          (extChartAt (𝓡 3) p).symm) x‖ ≤ M) ∧
        (∀ v : cZ, a * ‖v‖ ^ 2 ≤
          ((ebF e).metric t).c7
            (extChartAt (𝓡 3) p).symm x v v) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  have htI {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ Ico 0 1 := ⟨ht.1, ht.2.trans_lt hT⟩
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨a, ha, hell⟩ := b4G hcompact
    (fVi e).continuous.continuousOn
    (fun z hz v hv => pva e (htI hz.1) z.2 v hv)
  have hbound (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (bJt e t) x‖ ≤ C := by
    have hc : ContinuousOn
        (fun z : ℝ × cZ => iteratedFDeriv ℝ j (bJt e z.1) z.2)
        (Icc 0 T ×ˢ K) :=
      ((fVi e).contDiffOn.c2C
        (U := univ) (S := univ) isOpen_univ j).continuousOn.mono
          (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc
    exact ⟨max C 1, le_max_right _ _, fun t ht x hx =>
      (hC (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)⟩
  choose C hC hb using hbound
  let M := ∑ j ∈ Finset.range (m + 1), C j
  have hCM (j : ℕ) (hj : j ≤ m) : C j ≤ M :=
    Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i)) (by simpa using hj)
  refine ⟨a, M, ha, (hC 0).trans (hCM 0 (Nat.zero_le m)), ?_⟩
  intro t ht p x hx hxU
  constructor
  · intro j hj
    rw [lNA e t (htI ht) p j x hxU]
    exact (hb j t ht x hx).trans (hCM j hj)
  · intro v
    rw [lNB e t (htI ht) p x hxU]
    exact hell (t, x) ⟨ht, hx⟩ v
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem wV9 (t : ℝ) {z : amy}
    (hz : 2 < z.2) (u v : cZ) :
    (cJF e t).inner (e.coordinate z) u v =
      cST (bTV t) z
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) v) := by
  have h := lPf e t hz
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) v)
  rwa [lPj e (by linarith),
    lPj e (by linarith)] at h
theorem wWa (t r : ℝ) {z : amy}
    (hz : 2 < z.2) (hrz : 2 < z.2 + r) (u v : cZ) :
    (cJF e t).inner (e.coordinate z) u v =
      (cJF e t).inner (amH e r (e.coordinate z))
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) (e.coordinate z) u)
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) (e.coordinate z) v) := by
  have hz0 : 0 < z.2 := by linarith
  have jP6 : 0 < z.2 + r := by linarith
  change bJt e (bTV t) (e.coordinate z) u v =
    bJt e (bTV t) (amH e r (e.coordinate z))
      (mfderiv (𝓡 3) (𝓡 3) (amH e r) (e.coordinate z) u)
      (mfderiv (𝓡 3) (𝓡 3) (amH e r) (e.coordinate z) v)
  erw [jP7 e r hz0 jP6,
    jP7 e r hz0 jP6, bPY e r hz0.le]
  exact (wV9 e t hz u v).trans
    (lPf e t (z := (z.1, z.2 + r)) hrz
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) v)).symm
theorem wVz (p : aoG e) (r : ℝ) (hr : -3 < r) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (x : aoG e), x ∈ dp8 e r →
      ∀ u v : TangentSpace (𝓡 3) x,
        (ebG e t).inner x u v =
          (ebG e t).inner (bd9 e p r x)
            (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x u)
            (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) x v) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t x hx u v
  rw [gFW, gFW,
    gFY e p r hr x hx, pvy e p r hx]
  rcases x with ⟨x, hxU⟩
  obtain ⟨z, hz, rfl⟩ := hxU
  have hz3 : 3 < z.2 := hz.2.1
  have hz0 : 0 ≤ z.2 := by linarith
  have jP6 : 0 ≤ z.2 + r := by linarith
  change amH e r (e.coordinate z) ∈ aoG e at hx
  rw [bPY e r hz0] at hx
  obtain ⟨w, hw, hweq⟩ := hx
  have hw0 : 0 ≤ w.2 := by have h := hw.2.1; linarith
  have heq := congrArg e.inverse hweq
  rw [e.aZ1 ⟨mem_univ _, hw0⟩,
    e.aZ1 (show (z.1, z.2 + r) ∈ univ ×ˢ Ici (0 : ℝ) from
      ⟨mem_univ _, jP6⟩)] at heq
  have ju := congrArg Prod.snd heq
  have hrz : 2 < z.2 + r := by have h := hw.2.1; dsimp only at ju; linarith
  exact wWa e t r (by linarith) hrz u v
theorem wVw {J : Set ℝ} (F : bY 3 cZ J)
    (oC : F.metric 0 = g) (s : ℝ) (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    (bhG e F s hs).metric 0 = (ebF e).metric 0 := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  apply Bundle.ContMDiffRiemannianMetric.fVP
  intro x
  ext u v
  rw [ewv e F s hs]
  change (F.metric 0).inner (amH e s x)
    (mfderiv (𝓡 3) (𝓡 3) (amH e s) x u)
    (mfderiv (𝓡 3) (𝓡 3) (amH e s) x v) = (ebG e 0).inner x u v
  rw [oC, gFW, show bTV 0 = 0 by
    simp [bTV], fl0]
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using
    (jP8 e hs x.property u v).symm
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
structure brk (h : RiemannianMetric 3 cZ)
    (M : ℕ → Type) [∀ k, Qc (M k)]
    [∀ k, Qe cZ (M k)] [∀ k, Qf (𝓡 3) ∞ (M k)] where
  time : ℝ
  af7 : 0 < time
  flow (k : ℕ) : bY 3 (M k) (Icc 0 time)
  source : ℕ → Set cZ
  dEA (k : ℕ) : IsOpen (source k)
  chart (k : ℕ) : cZ → M k
  a4n (k : ℕ) : Qq (𝓡 3) (𝓡 3) ∞ (chart k) (source k)
  is3 (k : ℕ) (x : cZ) (hx : x ∈ source k) :
    (mfderiv (𝓡 3) (𝓡 3) (chart k) x).IsInvertible
  pwS (k : ℕ) (x : cZ) (hx : x ∈ source k) :
    ((flow k).metric 0).c7 (chart k) x = h.jd x
  ewA (K : Set cZ) (hK : Qm K) :
    ∀ᶠ k : ℕ in atTop, K ⊆ source k
  apC : ℕ → ℝ
  bound_pos (m : ℕ) : 0 < apC m
  fV0 (m k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 time) (q : M k) :
    ((flow k).connection t).aah m q ≤ apC m
namespace brk
variable {h : RiemannianMetric 3 cZ} {M : ℕ → Type}
  [∀ k, Qc (M k)] [∀ k, Qe cZ (M k)]
  [∀ k, Qf (𝓡 3) ∞ (M k)] (A : brk h M)
theorem itf (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time) (q : M k) :
    ((A.flow k).connection t).iQ q ≤ A.apC 0 := by
  simpa only [aO.aXU] using A.fV0 0 k t ht q
noncomputable def coefficients (k : ℕ) (t : ℝ) (x : cZ) :
    cZ →L[ℝ] cZ →L[ℝ] ℝ :=
  ((A.flow k).metric t).c7 (A.chart k) x
theorem is4 (k : ℕ) :
    Qj ℝ ∞ (fun p : ℝ × cZ => A.coefficients k p.1 p.2)
      (Icc 0 A.time ×ˢ A.source k) :=
  (A.flow k).smooth.eTW
    (A.dEA k) (A.a4n k)
theorem cl0 (k m : ℕ) :
    Qj ℝ ∞
      (fun p : ℝ × cZ => iteratedFDeriv ℝ m (A.coefficients k p.1) p.2)
      (Icc 0 A.time ×ˢ A.source k) :=
  (A.is4 k).c2C (A.dEA k) m
theorem is9 (k m : ℕ) {x : cZ}
    (hx : x ∈ A.source k) :
    ContinuousOn (fun t => iteratedFDeriv ℝ m (A.coefficients k t) x) (Icc 0 A.time) := by
  apply (A.cl0 k m).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
  exact fun _ ht => ⟨ht, hx⟩
theorem itd (k m : ℕ) {x : cZ}
    (hx : x ∈ A.source k) {t : ℝ} (ht : t ∈ Ioo 0 A.time) :
    Ql ℝ (fun s => iteratedFDeriv ℝ m (A.coefficients k s) x) t := by
  have aox := (A.cl0 k m).mono
    (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  exact ((aox.contDiffAt
    ((isOpen_Ioo.prod (A.dEA k)).mem_nhds ⟨ht, hx⟩)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
theorem itg (k : ℕ) {x : cZ} (hx : x ∈ A.source k) :
    A.coefficients k 0 x = h.jd x := A.pwS k x hx
theorem fV1 (k m : ℕ) {x : cZ} (hx : x ∈ A.source k) :
    iteratedFDeriv ℝ m (A.coefficients k 0) x =
      iteratedFDeriv ℝ m h.jd x := by
  have heq : A.coefficients k 0 =ᶠ[𝓝 x] h.jd := by
    filter_upwards [(A.dEA k).mem_nhds hx] with y hy
    exact A.itg k hy
  exact (heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
end brk
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Bundle
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem wRd {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (u v w z : Qa ℝ (Fin n)) :
    Continuous (fun x : Qa ℝ (Fin n) => D.jW x u v w z) := by
  let X : Fin 4 → (y : Qa ℝ (Fin n)) → Qb (𝓡 n) y :=
    fun i _ => ![u, v, w, z] i
  have hX (i : Fin 4) : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y (X i y)) := by
    intro x
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa [X] using
      (contMDiffAt_const (I := 𝓡 n) (I' := 𝓡 n) (c := ![u, v, w, z] i) (x := x))
  have h := D.cYF.2 Set.univ isOpen_univ X
    (fun i => (hX i).contMDiffOn)
  have hs : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x : Qa ℝ (Fin n) => D.jW x u v w z) := by
    simpa [X, aO.wX] using contMDiffOn_univ.mp h
  exact hs.continuous
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qe E₃ M] [Qf (𝓡 3) ∞ M]
  [T3Space M] [Qr M] [Qt M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable {C : l5.{u}} {origin scale : ℝ}
  {K : Set ℝ} {U : Set C.carrier}
theorem wOt
    (e : abI (G) C origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K)
    (base : C.carrier) (hzero : 0 ∈ K) {V : Set C.carrier}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (K' : Set ℝ) (hK' : K' ⊆ K) (lM8 : IsPreconnected K') (hzero' : 0 ∈ K')
    {s : ℝ} (hs : s ∈ K') {x : C.carrier} (hx : x ∈ V)
    (v w : Qb (𝓡 3) x) :
    (flI R e base hzero V K' hK').abL s hs
      (e.forward 0 hzero x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x w) =
      e.abL s (hK' hs) x v w := by
  let e' := flI R e base hzero V K' hK'
  let f := dpW R e 0 hzero
  let f' := dpW R e' 0 hzero'
  have hV' : IsOpen (e.forward 0 hzero '' V) := e.irl hU hV hVU hzero
  have hx' : e.forward 0 hzero x ∈ e.forward 0 hzero '' V := mem_image_of_mem _ hx
  have he := ((e.aa6 0 hzero).contMDiffAt
    (hU.mem_nhds (hVU hx))).mdifferentiableAt (by simp)
  have hf' := ((lM9 R e' hzero').contMDiffAt
    (hV'.mem_nhds hx')).mdifferentiableAt (by simp)
  have hcomp : f' ∘ e.forward 0 hzero = f :=
    wOu R e base hzero V K' hK' hzero'
  have hlocal : f' ∘ e.forward 0 hzero =ᶠ[𝓝 x] f :=
    Filter.Eventually.of_forall (congrFun hcomp)
  have hd : (mfderiv (𝓡 3) (𝓡 3) f' (e.forward 0 hzero x)).comp
      (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x) = mfderiv (𝓡 3) (𝓡 3) f x :=
    (mfderiv_comp x hf' he).symm.trans hlocal.mfderiv_eq
  have hnew := lNa R e' hV' lM8
    hzero' hs hx'
    (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x w)
  have hold := lNa R e hU hK
    hzero (hK' hs) (hVU hx) v w
  refine hnew.trans (?_ : _ = e.abL s (hK' hs) x v w)
  rw [hold]
  change scale * (F.metric ((origin + 0 / scale) + s / scale)).inner
      (f' (e.forward 0 hzero x))
      ((mfderiv (𝓡 3) (𝓡 3) f' (e.forward 0 hzero x))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x v))
      ((mfderiv (𝓡 3) (𝓡 3) f' (e.forward 0 hzero x))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x w)) =
    scale * (F.metric (origin + s / scale)).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
  rw [show (origin + 0 / scale) + s / scale = origin + s / scale by simp]
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  apply congrArg (fun a : ℝ => scale * a)
  exact (congrArg₂ (fun V W : E₃ => (F.metric (origin + s / scale)).inner
    (f' (e.forward 0 hzero x)) V W) hv hw).trans
      (congrArg (fun y : M => (F.metric (origin + s / scale)).inner y
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
        (congrFun hcomp x))
theorem wOv
    (e : abI (G) C origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K)
    (base : C.carrier) (hzero : 0 ∈ K) {V : Set C.carrier}
    (hV : IsOpen V) (hVU : V ⊆ U)
    (K' : Set ℝ) (hK' : K' ⊆ K) (lM8 : IsPreconnected K') (hzero' : 0 ∈ K')
    {s : ℝ} (hs : s ∈ K') {coordinate : e8 → C.carrier}
    {z : e8}
    (apV : Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z)
    (hz : coordinate z ∈ V) (v w : aiK z) :
    avJ
      (flI R e base hzero V K' hK')
      (e.forward 0 hzero ∘ coordinate) s z v w =
      avJ e coordinate s z v w := by
  have he := ((e.aa6 0 hzero).contMDiffAt
    (hU.mem_nhds (hVU hz))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z he apV
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  simp only [avJ, dif_pos hs, dif_pos (hK' hs), Function.comp_apply]
  exact (congrArg₂ (fun v' w' : E₃ =>
    (flI R e base hzero V K' hK').abL s hs
      (e.forward 0 hzero (coordinate z)) v' w') hv hw).trans
      (wOt R e hU hK base hzero hV hVU
        K' hK' lM8 hzero' hs hz
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w))
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qe E₃ M]
  [Qf (𝓡 3) ∞ M] [T2Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem lNq (n : ℕ)
    (hn : n + 1 ≤ Nat.floor N.epsilon⁻¹) (a : M) {H : Set E₃}
    (hH : Qm H) (hHt : H ⊆ (extChartAt (𝓡 3) a).target) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, s) ∈ (extChartAt (𝓡 3) a).source →
      (extChartAt (𝓡 3) a) (N.cO (q, s)) ∈ H →
      ∀ j ≤ n + 2, ‖iteratedFDeriv ℝ j
        ((extChartAt (𝓡 3) a) ∘ N.bhF q s) 0‖ ≤ D := by
  let c := extChartAt (𝓡 3) a
  let gN : RiemannianMetric 3 M := M13.ado g (N.scale⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr N.iO))
  let B := gN.c7 c.symm
  obtain ⟨b, hb, KB, hKB, a34⟩ :=
    gN.wPW a hH hHt (n + 1)
  obtain ⟨KA, hKA, aUl⟩ :=
    psU (n + 1) N.epsilon
  let alpha := min (1 / 2 : ℝ) b
  have aal : 0 < alpha := lt_min (by norm_num) hb
  let K := max KA KB
  have hK : 1 ≤ K := hKA.trans (le_max_left _ _)
  obtain ⟨D, hD, bfd⟩ :=
    aF4.psg (E := E₃) n aal hK
  refine ⟨D, hD, ?_⟩
  intro q s hs hsource hcenter j hj
  let φ := N.bhF q s
  let f := c ∘ φ
  have hφ0 : φ 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  have hf0 : f 0 = c (N.cO (q, s)) := congrArg c hφ0
  obtain ⟨gE, _DE, V, hV, h0V, mJ, hcoeff, _hscalar⟩ :=
    N.lMY q s hs
  let A := gE.jd
  have hφ : Qq (𝓡 3) (𝓡 3) ∞ φ V := fun x hx =>
    (N.cnp q s (mJ x hx)).contMDiffWithinAt
  let U := V ∩ φ ⁻¹' c.source
  have hU : IsOpen U := hφ.continuousOn.isOpen_inter_preimage hV
    (isOpen_extChartAt_source a)
  have h0U : (0 : E₃) ∈ U := ⟨h0V, by
    change φ 0 ∈ c.source
    rw [hφ0]
    exact hsource⟩
  have hmap : MapsTo f U c.target := fun x hx => c.map_source hx.2
  have hf : Qj ℝ ∞ f U := by
    intro x hx
    apply (contMDiffAt_iff_contDiffAt.mp ?_).contDiffWithinAt
    exact ((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds hx.2)).comp x
        (N.cnp q s (mJ x hx.1))
  have d7 (x : E₃) (hx : x ∈ U) (v w : E₃) :
      A x v w = B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    have he := gN.lNr a
      ((N.cnp q s (mJ x hx.1)).mdifferentiableAt
        (by simp)) hx.2
    calc
      A x v w = N.scale⁻¹ ^ 2 * g.c7 φ x v w :=
        congrArg (fun L : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => L v w) (hcoeff x hx.1)
      _ = gN.c7 φ x v w := rfl
      _ = _ := (congrArg (fun L : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => L v w) he).symm
  have hAj : ∀ l ≤ n + 1, ‖iteratedFDeriv ℝ l A 0‖ ≤ KA := by
    apply aUl
      (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
      N.aj0.close hn q s hs gE
    intro i l
    filter_upwards [hV.mem_nhds h0V] with x hx
    exact (congrArg (fun L : E₃ →L[ℝ] E₃ →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ l)) (hcoeff x hx)).trans
      (N.lM0 q s (mJ x hx) i l)
  have lNs (v : E₃) : alpha * ‖v‖ ^ 2 ≤ A 0 v v := by
    calc
      _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ N.scale⁻¹ ^ 2 * g.c7 φ 0 v v :=
        N.psV q s hs v
      _ = A 0 v v :=
        (congrArg (fun L : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => L v v) (hcoeff 0 h0V)).symm
  have bdS : f 0 ∈ H := by rw [hf0]; exact hcenter
  apply bfd A B f U c.target 0 hU (isOpen_extChartAt_target a) h0U
    (fun x _ => (gE.afL x).contDiffWithinAt)
    (gN.apf a) hf
    (fun x _ => gE.akx x)
    (fun _ hx => gN.aDh a hx)
    (fun y _ v w => gN.symm _ _ _) hmap d7
    ((a34 _ bdS).1.trans (le_max_right _ _))
    (fun l hl => (hAj l hl).trans (le_max_left _ _))
    (fun l hl => ((a34 _ bdS).2.1 l hl).trans (le_max_right _ _))
    lNs (fun v => ?_) j hj
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    ((a34 _ bdS).2.2 v)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T3Space M] [Qr M] [Qt M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem psW
    {J : Set ℝ} {L : akC.{u} J}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI (G) L.rS origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K) (chz : UniqueDiffOn ℝ K)
    (q : L.rS.carrier) (r : ℕ) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3))
    (hp : p.1 ∈ K ∧ p.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    iteratedFDeriv ℝ r (fun y => azQ e q a b (p.1, y)) p.2 =
      (iteratedFDerivWithin ℝ r (azQ e q a b)
        (K ×ˢ (extChartAt (𝓡 3) q).target) p).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) := by
  apply jPg
    (ps3 R e hU hK hp.1 q a b)
    chz ((continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU) inter_subset_left hp.1 hp.2
  exact WithTop.coe_le_coe.mpr le_top
theorem prT
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (q : C.limit.rS.carrier)
    (r : ℕ) (a b : Fin 3) (z : ℝ × EuclideanSpace ℝ (Fin 3))
    (hz : z ∈ aXr C.limit q) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => azQ (C.embedding k) q a b (z.1, y)) z.2)
      atTop (𝓝 (iteratedFDeriv ℝ r
        (fun y => d5.ahT C.limit.carrier q
          (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2)) := by
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r =>
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  have h := P.continuous.continuousAt.tendsto.comp
    (C.wQb q r a b z hz)
  have hlim : iteratedFDeriv ℝ r
      (fun y => d5.ahT C.limit.carrier q
        (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2 =
      P (iteratedFDerivWithin ℝ r
        (d5.ahT C.limit.carrier q
          (fun t x v w => (C.limit.flow.metric t).inner x v w) a b)
        (aXr C.limit q) z) :=
    flM (C.limit.flow.dSp q a b)
      hJ (isOpen_extChartAt_target q) hz.1 hz.2 (WithTop.coe_le_coe.mpr le_top)
  rw [← hlim] at h
  apply h.congr'
  obtain ⟨j, hj⟩ := C.aoZ
    (isCompact_singleton (x := (extChartAt (𝓡 3) q).symm z.2))
  have htime := C.exhaustion.bJr {z.1} isCompact_singleton
    (singleton_subset_iff.mpr hz.1)
  filter_upwards [eventually_ge_atTop j, htime] with k hk htk
  exact (psW R (C.embedding k)
    (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected
    (uniqueDiffOn_Icc (neg_lt_zero.mpr (C.exhaustion.af7 k))) q r a b z
    ⟨htk (mem_singleton _), hz.2,
      C.exhaustion.avu hk (hj (mem_singleton _))⟩).symm
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
noncomputable section
variable {n : ℕ} {I : mO}
  {F : bY n (Qa ℝ (Fin n)) I.domain}
def itn {T tau : ℝ}
    (q : adA F T 0 tau) (A : a1F q) :
    agB (n := n) (abF 0 tau) A.curve
      (acy (n := n) A.curve (abF 0 tau)) :=
  ptZ A.curve (abF 0 tau) A.domain
    A.acq A.adn
    (by simpa only [abF, Real.sqrt_zero] using
      (uniqueDiffOn_Icc (Real.sqrt_pos.mpr q.ordered))) A.smooth
set_option backward.isDefEq.respectTransparency false in
def jQF
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T tau : ℝ} (q : adA F T 0 tau) (A : a1F q) :
    ahK (aY6 R asq)
      (cS6 R.product.amx T A.curve)
      (abF 0 tau)
      (gFL R.product.amx R.product.aGg T A.curve) := by
  let B := w1i R asq
    (cS6 R.product.amx T A.curve)
    (jV (n := n) A.curve) (abF 0 tau) A.domain
    A.acq A.adn (lOh A.acq A.smooth)
  refine { B with agrees := ?_ }
  intro s _
  exact lOk R.product _ _ _
set_option backward.isDefEq.respectTransparency false in
theorem w1r
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T tau : ℝ} (q : adA F T 0 tau) (A : a1F q)
    {s : ℝ} (hs : s ∈ abF 0 tau) :
    as7 (aY6 R asq)
      (cS6 R.product.amx T A.curve)
      (abF 0 tau)
      (gFL R.product.amx R.product.aGg T A.curve)
      (jQF R asq q A) s =
      R.product.aGg.abS
        ((R.product.oZ.interval I).aD4 (T - s ^ 2)) (A.curve s)
        (ajM F (fun r => T - r ^ 2) A.curve
          (acy A.curve (abF 0 tau))
          (abF 0 tau) (itn q A) s) := by
  let : Qd (Qb (gI n)
      (cS6 R.product.amx T A.curve s)) :=
    inferInstanceAs (Qd (ahC n))
  let : Qk ℝ (Qb (gI n)
      (cS6 R.product.amx T A.curve s)) :=
    inferInstanceAs (Qk ℝ (ahC n))
  have hK : UniqueDiffOn ℝ (abF 0 tau) := by
    simpa only [abF, Real.sqrt_zero] using
      (uniqueDiffOn_Icc (Real.sqrt_pos.mpr q.ordered))
  have abx := (itn q A).agrees s hs
  change jV (n := n) A.curve s =
    acy (n := n) A.curve (abF 0 tau) s at abx
  have ha := lOh A.acq A.smooth
  have jQG := pxi R.product
    (cS6 R.product.amx T A.curve s)
    ((ha.contDiffAt (A.acq.mem_nhds (A.adn hs))).differentiableAt
      (by simp)).hasDerivAt
  have hpar := jQG.deriv
  have hd := pt1 R.product.amx R.product.aGg T
    (fun _ hr => gGe q hr) hs (hK s hs)
    ((A.smooth.contMDiffAt (A.acq.mem_nhds (A.adn hs))).mdifferentiableAt
      (by simp))
  change deriv (fun r => b6P R.product
      (cS6 R.product.amx T A.curve s)
      (jV (n := n) A.curve r)) s +
    aYW R.aIM
      (fun z => b6P R.product z (jV (n := n) A.curve s))
      (cS6 R.product.amx T A.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
        (cS6 R.product.amx T A.curve)
        (abF 0 tau) s 1) = _
  rw [hpar, hd]
  dsimp only [cS6, gFL]
  rw [wT6 R F.connection,
    lOk]
  dsimp only [ajM, itn,
    ptZ]
  rw [(R.product.oZ.interval I).cgb (gGe q hs),
    ← abx]
  exact (R.product.aGg.abS _ _).map_add _ _ |>.symm
end
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [Qr M] [Qt M]
  {I : mO} {F : bY n M I.domain}
  (R : asF F.metric I)
  (asq : a0G R.aIM)
  {T aUx : ℝ} (hT : T ∈ I.domain)
  (out : eOR (aY6 R asq) M I
    R.product.amx R.product.aGg F T aUx
    (itm (I := I) (F := F) R asq hT aUx))
include hT out
theorem w1K {a b : ℝ}
    {x y x' y' : (aY6 R asq).Point}
    (p : zH (aY6 R asq) T a b x y)
    (q : zH (aY6 R asq) T a b x' y')
    (hb : b ≤ aUx) (hp : ajV p)
    (hpq : EqOn p.curve q.curve (Icc a b)) : ajV q := by
  have hx : x ∈ range R.product.amx.tol9 := by
    rw [cIe]; trivial
  have hx' : x' ∈ range R.product.amx.tol9 := by
    rw [cIe]; trivial
  have hpc : ∀ s ∈ Icc a b, p.curve s ∈ range R.product.amx.tol9 := by
    intro s _; rw [cIe]; trivial
  have hqc : ∀ s ∈ Icc a b, q.curve s ∈ range R.product.amx.tol9 := by
    intro s _; rw [cIe]; trivial
  apply (out.gxm a b x' y' hb hx' q hqc).mpr
  apply M10.eQ0 ((out.gxm a b x y hb hx p hpc).mp hp)
  intro s hs
  exact congrArg (bld R.product) (hpq hs)
theorem w1L {tau : ℝ}
    {x : (aY6 R asq).Point}
    (E : acB (aY6 R asq) T x)
    (H : alT (aY6 R asq) T tau x E)
    (hmax : tau ≤ aUx) (Z : (aY6 R asq).Horizontal x)
    (hZ : Z ∈ H.carrier) :
    E.bmG Z (Real.sqrt tau) = aat F T
      (bld R.product x)
      (bld R.product (H.av4 Z)) tau := by
  have hs := H.awG Z hZ
  have hpos := Real.sqrt_pos.mpr H.ai5
  have hsq := Real.sq_sqrt H.ai5.le
  have hmin : ajV (E.path Z (Real.sqrt tau) hs hpos) := by
    have hex : ∃ p : zH (aY6 R asq)
        T 0 ((Real.sqrt tau) ^ 2) x (H.av4 Z),
        EqOn p.curve (fun r => E.gamma Z (Real.sqrt r))
          (Icc 0 ((Real.sqrt tau) ^ 2)) ∧ ajV p := by
      rw [hsq]
      obtain ⟨p, hp, hmin, _⟩ := H.c0L Z hZ
      exact ⟨p, hp, hmin⟩
    obtain ⟨p, hp, hmin⟩ := hex
    apply w1K R asq hT out p
      (E.path Z (Real.sqrt tau) hs hpos) (by rwa [hsq]) hmin
    intro r hr
    exact (hp hr).trans (E.cH8 Z (Real.sqrt tau) hs hpos r hr).symm
  rw [E.fNx Z (Real.sqrt tau) hs hpos hmin, hsq,
    ← H.cgc Z hZ]
  apply out.gxn tau x (H.av4 Z) H.ai5 hmax
    E.a0H (H.bhl Z hZ)
  all_goals rw [cIe]; trivial
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
def aST {g0 : k5} (F : ao0 g0) :
    mO where
  domain := Ico 0 F.lifetime
  ordConnected := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, F.ayl⟩, F.lifetime / 2,
    ⟨by linarith [F.ayl], by linarith [F.ayl]⟩,
    by linarith [F.ayl]⟩
theorem w1F {g0 : k5}
    (F : ao0 g0) (P : byI) :
    ∃ R : asF F.flow.metric (aST F),
      a0G R.aIM :=
  P.dno cZ (aST F) F.flow
set_option backward.isDefEq.respectTransparency false in
theorem w1H {g0 : k5}
    (F : ao0 g0) (P : byI)
    (R : asF F.flow.metric (aST F))
    (asq : a0G R.aIM)
    {t : ℝ} (ht : t ∈ Ioo 0 F.lifetime) :
    Nonempty (eOR (aY6 R asq)
      cZ (aST F)
      R.product.amx R.product.aGg F.flow t t
      (itm (I := aST F)
        (F := F.flow) R asq ⟨ht.1.le, ht.2⟩ t)) := by
  have ko : Icc (t - t) t ⊆ (aST F).domain := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
  have kq : azg F.flow (Icc (t - t) t) := by
    constructor
    · intro u hu
      exact eTQ F P.curvature (ko hu)
    · simpa only [sub_self] using F.bf1 t ht.1.le ht.2
  obtain ⟨out, _⟩ := P.d7W
    ((aST F).domain × cZ) (fun p => p.1.val)
    (aST F) (aY6 R asq) P.eTv
    cZ (aST F) R.product.amx
    R.product.aGg F.flow t t ⟨ht.1.le, ht.2⟩ ht.1 ko kq
    (itm (I := aST F)
      (F := F.flow) R asq ⟨ht.1.le, ht.2⟩ t)
  exact ⟨out⟩
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem kUv
    (g : RiemannianMetric n M)
    (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (he : Qq (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qq (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {q : M} (hq : q ∈ e.target)
    (afr : ∀ w : Qa ℝ (Fin n),
      g.inner q (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) (e.symm q))
        (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) w) = inner ℝ (e.symm q) w) :
    HasFDerivAt
      (fun y => ‖e.symm ((extChartAt (𝓡 n) q).symm y)‖ ^ 2 / 2)
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
        g.inner q (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) (e.symm q)))
      (extChartAt (𝓡 n) q q) := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) q
  have hcq : c.symm (c q) = q := c.left_inv (mem_extChartAt_source q)
  have cy6 : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hc : Qs (𝓡 n) (𝓡 n) c.symm (c q) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))).mdifferentiableAt
        (by norm_num)
  have hd := mfderiv_comp_of_eq (cy6.mdifferentiableAt_symm hq) hc hcq
  have hJh (u : E) : mfderiv (𝓡 n) (𝓡 n) c.symm (c q) u = u := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := q)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact congrArg (fun L => L u) h
  have hd' : fderiv ℝ (e.symm ∘ c.symm) (c q) = mfderiv (𝓡 n) (𝓡 n) e.symm q := by
    apply ContinuousLinearMap.ext
    intro u
    have h := congrArg (fun L => L u) hd
    change (mfderiv (𝓡 n) (𝓡 n) (e.symm ∘ c.symm) (c q)) u =
      (mfderiv (𝓡 n) (𝓡 n) e.symm (c.symm (c q)))
        ((mfderiv (𝓡 n) (𝓡 n) c.symm (c q)) u) at h
    rw [hJh] at h
    rw [mfderiv_eq_fderiv] at h
    change (fderiv ℝ (e.symm ∘ c.symm) (c q)) u =
      (mfderiv (𝓡 n) (𝓡 n) e.symm (c.symm (c q))) u at h
    exact h.trans (congrArg (fun z : M => (mfderiv (𝓡 n) (𝓡 n) e.symm z) u) hcq)
  have hi : Ql ℝ (e.symm ∘ c.symm) (c q) :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((cy6.mdifferentiableAt_symm hq).comp_of_eq (c q) hc hcq)
  have hs := hi.hasFDerivAt.norm_sq.const_smul (1 / 2 : ℝ)
  have hs' := hs.congr_of_eventuallyEq
    (show (fun y : E => ‖e.symm (c.symm y)‖ ^ 2 / 2) =ᶠ[𝓝 (c q)]
      (1 / 2 : ℝ) • (fun y : E => ‖(e.symm ∘ c.symm) y‖ ^ 2) from
      Eventually.of_forall (fun y => by
        change ‖e.symm (c.symm y)‖ ^ 2 / 2 = (1 / 2 : ℝ) * ‖e.symm (c.symm y)‖ ^ 2
        ring))
  apply hs'.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  have wL := congrArg (fun L => L u) (cy6.comp_symm_deriv hq)
  have hg := afr (mfderiv (𝓡 n) (𝓡 n) e.symm q u)
  change (mfderiv (𝓡 n) (𝓡 n) e (e.symm q))
    ((mfderiv (𝓡 n) (𝓡 n) e.symm q) u) = u at wL
  rw [wL] at hg
  simp only [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply, hcq]
  have hdu := congrArg (fun A : E →L[ℝ] E => A u) hd'
  rw [hdu]
  ring_nf
  exact hg.symm
theorem oaT
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {r : ℝ}
    {v w : Qa ℝ (Fin n)}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (heq : f v = f w) (hne : v ≠ w)
    (ev ew : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (hvs : v ∈ ev.source) (hws : w ∈ ew.source)
    (hev : EqOn f ev ev.source) (hew : EqOn f ew ew.source)
    (dOg : Qq (𝓡 n) (𝓡 n) ∞ ev ev.source)
    (cGT : Qq (𝓡 n) (𝓡 n) ∞ ew ew.source)
    (eKA : Qq (𝓡 n) (𝓡 n) ∞ ev.symm ev.target)
    (eKB : Qq (𝓡 n) (𝓡 n) ∞ ew.symm ew.target)
    (oaU : ∀ a : Qa ℝ (Fin n),
      g.inner (f v) (mfderiv (𝓡 n) (𝓡 n) ev v v)
        (mfderiv (𝓡 n) (𝓡 n) ev v a) = inner ℝ v a)
    (oaV : ∀ a : Qa ℝ (Fin n),
      g.inner (f v) (mfderiv (𝓡 n) (𝓡 n) ew w w)
        (mfderiv (𝓡 n) (𝓡 n) ew w a) = inner ℝ w a)
    (hmin : ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
      f x = f y → x ≠ y → max ‖v‖ ‖w‖ ≤ max ‖x‖ ‖y‖) :
    mfderiv (𝓡 n) (𝓡 n) ev v v = -mfderiv (𝓡 n) (𝓡 n) ew w w := by
  let E := Qa ℝ (Fin n)
  have hfv : ContinuousAt f v := (ev.continuousAt hvs).congr
    (hev.eventuallyEq_of_mem (ev.open_source.mem_nhds hvs)).symm
  have hfw : ContinuousAt f w := (ew.continuousAt hws).congr
    (hew.eventuallyEq_of_mem (ew.open_source.mem_nhds hws)).symm
  have hnorm := kUz hv hw heq hne hfv hfw ev ew
    hvs hws hev hew hmin
  have hvt : f v ∈ ev.target := (hev hvs).symm ▸ ev.map_source hvs
  have hwt : f v ∈ ew.target := heq.symm ▸ (hew hws).symm ▸ ew.map_source hws
  have hiv : ev.symm (f v) = v := by rw [hev hvs, ev.left_inv hvs]
  have hiw : ew.symm (f v) = w := by rw [heq, hew hws, ew.left_inv hws]
  have hvd (a : E) : mfderiv (𝓡 n) (𝓡 n) ev (ev.symm (f v)) a =
      mfderiv (𝓡 n) (𝓡 n) ev v a :=
    congrArg (fun z : E => (show E from mfderiv (𝓡 n) (𝓡 n) ev z a)) hiv
  have hwd (a : E) : mfderiv (𝓡 n) (𝓡 n) ew (ew.symm (f v)) a =
      mfderiv (𝓡 n) (𝓡 n) ew w a :=
    congrArg (fun z : E => (show E from mfderiv (𝓡 n) (𝓡 n) ew z a)) hiw
  have hdv := g.kUv ev dOg eKA hvt
    (by simpa only [hiv, hvd] using oaU)
  have hdw := g.kUv ew cGT eKB hwt
    (by simpa only [hiw, hwd] using oaV)
  simp only [hiv, hvd] at hdv
  simp only [hiw, hwd] at hdw
  have hlocal := tsC hv hw heq hne
    ev ew hvs hws hev hew hmin
  let c := extChartAt (𝓡 n) (f v)
  have hcq : c.symm (c (f v)) = f v := c.left_inv (mem_extChartAt_source (f v))
  have hc : Tendsto c.symm (𝓝 (c (f v))) (𝓝 (f v)) := by
    simpa [c, Tendsto] using (map_extChartAt_symm_nhdsWithin_range (I := 𝓡 n) (f v)).le
  have bbJ : IsLocalMin
      (fun y : E => max (‖ev.symm (c.symm y)‖ ^ 2 / 2)
        (‖ew.symm (c.symm y)‖ ^ 2 / 2)) (c (f v)) := by
    change ∀ᶠ y in 𝓝 (c (f v)), _ ≤ _
    simp only [hcq, hiv, hiw, hnorm, max_self]
    filter_upwards [hc hlocal] with y hy
    change max ‖ev.symm (f v)‖ ‖ew.symm (f v)‖ ≤
      max ‖ev.symm (c.symm y)‖ ‖ew.symm (c.symm y)‖ at hy
    simp only [hiv, hiw, hnorm, max_self] at hy
    rcases le_max_iff.mp hy with hy | hy
    · exact (div_le_div_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy) (by norm_num)).trans
        (le_max_left _ _)
    · exact (div_le_div_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy) (by norm_num)).trans
        (le_max_right _ _)
  apply tsb
    (show E →L[ℝ] E →L[ℝ] ℝ from g.inner (f v)) (g.symm (f v)) (g.pos (f v))
    hdv hdw ?_ bbJ
  have ayt : inner ℝ v v = inner ℝ w w := by
    simp only [real_inner_self_eq_norm_sq, hnorm]
  exact (oaU v).trans (ayt.trans (oaV w).symm)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qd E] [Qk ℝ E]
private theorem txT
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {u : ℝ → E} {t : ℝ}
    (hB : Ql ℝ B (u t)) (hC : Ql ℝ C (f (u t)))
    (aVs : (B (u t)).IsInvertible) (aHi : (C (f (u t))).IsInvertible)
    (bB9 : ∀ a b, C (f (u t)) a b = C (f (u t)) b a)
    (hf : Qh ℝ ∞ f (u t)) (hi : Function.Bijective (fderiv ℝ f (u t)))
    (d7 : ∀ᶠ y in 𝓝 (u t), ∀ a b,
      B y a b = C (f y) (fderiv ℝ f y a) (fderiv ℝ f y b))
    (hu : Qh ℝ ∞ u t)
    (ow : deriv (deriv (f ∘ u)) t =
      -ajp C (f (u t)) (deriv (f ∘ u) t) (deriv (f ∘ u) t)) :
    deriv (deriv u) t = -ajp B (u t) (deriv u t) (deriv u t) := by
  have fO : deriv (f ∘ u) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ f (u s) (deriv u s)) := by
    have hfn := ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
    have hun := ((hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [hu.continuousAt.eventually hfn, hun] with s hfs hus
    exact (hfs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hus.differentiableAt (by simp)).hasDerivAt |>.deriv
  have hud : Ql ℝ (deriv u) t := by
    exact (hu.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := (((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hu.differentiableAt (by simp)).hasDerivAt).clm_apply hud.hasDerivAt
  have kJ := fO.deriv_eq.trans hd.deriv
  have adx := nZx hB hC aVs aHi bB9
    hf hi.2 d7 (deriv u t)
  apply hi.1
  rw [map_neg, adx]
  rw [fO.self_of_nhds, kJ] at ow
  dsimp only [Function.comp_def] at ow
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (fderiv ℝ (fderiv ℝ f) (u t) (deriv u t) (deriv u t) +
        fderiv ℝ f (u t) (deriv (deriv u) t)) +
        ajp C (f (u t)) (fderiv ℝ f (u t) (deriv u t))
          (fderiv ℝ f (u t) (deriv u t)) := by abel
    _ = 0 := by rw [ow]; abel
end PoincareMT.abq
namespace PoincareMT.RiemannianMetric
open aOe abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem nPq
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {u : ℝ → Qa ℝ (Fin n)}
    {γ : ℝ → M} {I : Set ℝ} {t : ℝ}
    (he : Qo (𝓡 n) (𝓡 n) ∞ e (u t))
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e (u t)))
    (hu : Qh ℝ ∞ u t) (hγ : g.og γ I) (ht : t ∈ I)
    (r8 : (fun s => e (u s)) =ᶠ[𝓝 t] γ) :
    deriv (deriv u) t =
      -ajp (g.c7 e) (u t) (deriv u t) (deriv u t) := by
  let p := e (u t)
  let c := extChartAt (𝓡 n) p
  let f := c ∘ e
  let C := g.c7 c.symm
  have hp : e (u t) ∈ c.source := mem_extChartAt_source p
  have hpt : e (u t) = γ t := r8.self_of_nhds
  have hγp : γ t ∈ c.source := hpt ▸ hp
  have hf : Qh ℝ ∞ f (u t) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hp)).comp _ he)
  have hchain := mfderiv_comp (u t)
    (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hp))
    (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hfi : Function.Bijective (fderiv ℝ f (u t)) := by
    rw [hchain]
    exact (isInvertible_mfderiv_extChartAt hp).bijective.comp hi
  have hC : Qh ℝ ∞ C (f (u t)) :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hp))
  have d7 : ∀ᶠ y in 𝓝 (u t), ∀ a b,
      g.c7 e y a b = C (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) := by
    have hen := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (he.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    filter_upwards [hen, he.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hp)] with y hey hyp a b
    change e y ∈ c.source at hyp
    have hc := mfderiv_comp y
      (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hyp))
      (hey.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    have hinner := fa5 g (q := fun _ : ℝ => e y)
      (fun _ => mfderiv (𝓡 n) (𝓡 n) e y a)
      (fun _ => mfderiv (𝓡 n) (𝓡 n) e y b) (t := 0) hyp
    dsimp only [af5] at hinner
    change g.c7 e y a b = _
    rw [hc]
    exact hinner.symm
  apply txT
    ((g.aii he).differentiableAt (by simp))
    (hC.differentiableAt (by simp)) (g.aVi hi.1)
    (g.aDh p (c.map_source hp)) (fun a b => g.symm _ _ _)
    hf hfi d7 hu
  have heq : (f ∘ u) =ᶠ[𝓝 t] (c ∘ γ) :=
    r8.mono fun s hs => congrArg c hs
  have azn := (hγ.aQV ht p hγp).2.deriv
  rw [heq.deriv_eq, heq.deriv.deriv_eq]
  change deriv (deriv (c ∘ γ)) t =
    -ajp C (c (e (u t))) (deriv (c ∘ γ) t) (deriv (c ∘ γ) t)
  rw [hpt]
  exact azn
theorem nPr
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {u : ℝ → Qa ℝ (Fin n)}
    {γ : ℝ → M} {t : ℝ}
    (he : Qs (𝓡 n) (𝓡 n) e (u t))
    (hu : Ql ℝ u t) (r8 : (e ∘ u) =ᶠ[𝓝 t] γ) :
    g.c7 e (u t) (deriv u t) (deriv u t) =
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
  have hd := mfderiv_comp t he hu.mdifferentiableAt
  rw [r8.mfderiv_eq, mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 =
    mfderiv (𝓡 n) (𝓡 n) e (u t) (fderiv ℝ u t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul] at hv
  change g.inner (e (u t)) (mfderiv (𝓡 n) (𝓡 n) e (u t) (deriv u t))
    (mfderiv (𝓡 n) (𝓡 n) e (u t) (deriv u t)) = _
  rw [← hv, show e (u t) = γ t from r8.self_of_nhds]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem kUj
    {e : Qa ℝ (Fin n) → M} (v w : Qa ℝ (Fin n))
    {t : ℝ} {a : M}
    (he : Qo (𝓡 n) (𝓡 n) ∞ e (t • v))
    (ha : e (t • v) ∈ (extChartAt (𝓡 n) a).source) :
    Qh ℝ ∞ (af5 (fun s : ℝ => e (s • v)) a
      (fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
        (fun s : ℝ => e (τ • (v + s • w))) 0 1)) t := by
  let c := extChartAt (𝓡 n) a
  let q := c ∘ e
  let V : ℝ → Qa ℝ (Fin n) := fun s => s • fderiv ℝ q (s • v) w
  have hq : Qh ℝ ∞ q (t • v) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using ha)).comp _ he)
  have w8 : ContinuousAt (fun s : ℝ => s • v) t := by fun_prop
  have iJ : ∀ᶠ s : ℝ in 𝓝 t,
      Qs (𝓡 n) (𝓡 n) e (s • v) ∧ e (s • v) ∈ c.source := by
    have hdiff := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (he.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    have hsource := he.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
    filter_upwards [w8 (hdiff.and hsource)] with s hs
    exact ⟨hs.1.mdifferentiableAt (by simp), hs.2⟩
  have dkB : af5 (fun s : ℝ => e (s • v)) a
      (fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
        (fun s : ℝ => e (τ • (v + s • w))) 0 1) =ᶠ[𝓝 t] V := by
    filter_upwards [iJ] with s hs
    have hd := mfderiv_comp (s • v)
      (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hs.2)) hs.1
    rw [mfderiv_eq_fderiv] at hd
    change mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (s • (v + r • w))) 0 1) = V s
    rw [em4 v w s hs.1]
    have hd1 := congrArg (fun L => L (s • w)) hd
    change fderiv ℝ q (s • v) (s • w) =
      mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
        (mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w)) at hd1
    rw [← hd1]
    exact map_smul _ _ _
  have hV : Qh ℝ ∞ V t :=
    contDiffAt_id.smul (((hq.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).comp (f := fun s : ℝ => s • v) t (by fun_prop))
  exact hV.congr_of_eventuallyEq dkB
end PoincareMT.RiemannianMetric
end
end
section
set_option autoImplicit true
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section
namespace PoincareMT.Conjugate.Realization
open RiemannianMetric aOe
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem aVh [T2Space M]
    {g : RiemannianMetric n M} {γ : ℝ → M} {S : Set ℝ}
    (hγ : g.og γ S) {t : ℝ} (ht : t ∈ S) :
    Qo 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ t := by
  let p := γ t
  let v := deriv (fun u => extChartAt (𝓡 n) p (γ u)) t
  obtain ⟨V, δ, Φ, hV, hz, _, hδ, hΦ, oC, an1⟩ :=
    g.gn7 p v
  let z := (extChartAt (𝓡 n) p p, v)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hγ' : g.og γ {t} := fun u hu => by
    subst u
    exact hγ t ht
  have heq := hγ'.jjB (convex_singleton t) p hδ
    (fun u hu => ⟨(an1 z hz u hu).1, (an1 z hz u hu).2.1⟩)
    (a := t) (b := t) (mem_singleton t) (mem_singleton t) (mem_extChartAt_source p)
    (oC z hz) (by simpa only [sub_self] using h0)
  have yA : Qh ℝ ∞ (fun u : ℝ => Φ (z, u - t)) t := by
    have hΦ0 : Qh ℝ ∞ Φ (z, t - t) :=
      hΦ.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds (by
        simpa only [sub_self] using
          (show (z, (0 : ℝ)) ∈ V ×ˢ Ioo (-δ) δ from ⟨hz, h0⟩)))
    have htime : Qh ℝ ∞ (fun u : ℝ => (z, u - t)) t :=
      contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)
    simpa only [Function.comp_def] using hΦ0.comp t htime
  have htarget : (Φ (z, t - t)).1 ∈ (extChartAt (𝓡 n) p).target := by
    simpa only [sub_self] using (an1 z hz 0 h0).1
  have hsmooth := ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htarget)).comp t
      (contMDiffAt_iff_contDiffAt.mpr yA.fst)
  exact hsmooth.congr_of_eventuallyEq heq
theorem e9r (g : RiemannianMetric n M) (p : M) (S : Set ℝ) :
    g.og (fun _ : ℝ => p) S := by
  intro t ht
  refine ⟨p, fun _ => extChartAt (𝓡 n) p p, fun _ => 0, ?_⟩
  apply Filter.Eventually.of_forall
  intro u
  refine ⟨((extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p)).symm,
    mem_extChartAt_target p, hasDerivAt_const u _, ?_⟩
  simpa [ajp, asL] using
    (hasDerivAt_const u (0 : Qa ℝ (Fin n)))
theorem kUL (g : RiemannianMetric n M) (p : M)
    (v : Qa ℝ (Fin n)) :
    ∃ (δ : ℝ) (η : ℝ → M), 0 < δ ∧ g.og η (Ioo (-δ) δ) ∧
      η 0 = p ∧ Qu (fun s => extChartAt (𝓡 n) p (η s)) v 0 ∧
      (v = 0 → ∀ s, η s = p) := by
  by_cases hv : v = 0
  · refine ⟨1, fun _ => p, by norm_num, e9r g p _, rfl, ?_,
      fun _ _ => rfl⟩
    simpa only [hv] using hasDerivAt_const (0 : ℝ) (extChartAt (𝓡 n) p p)
  · obtain ⟨δ, hδ, _, η, hη, hη0, hηv⟩ := g.enw p v
    exact ⟨δ, η, hδ, hη, hη0, hηv, fun h => (hv h).elim⟩
theorem obS
    {g : RiemannianMetric n M} {η : ℝ → M} {S : Set ℝ}
    (hη : g.og η S) (h0 : (0 : ℝ) ∈ S) {p β : M}
    (hp : η 0 = p) {v : Qa ℝ (Fin n)}
    (hv : Qu (fun s => extChartAt (𝓡 n) p (η s)) v 0)
    (hβ : p ∈ (extChartAt (𝓡 n) β).source) :
    Qu (fun s => extChartAt (𝓡 n) β (η s))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) β) p v) 0 := by
  subst p
  have hd := (hη.contMDiffAt h0).mdifferentiableAt one_ne_zero
  have hc := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
    (mem_chart_source _ (η 0))).mdifferentiableAt (by simp)
  have heq := congrArg (fun L => L 1) (mfderiv_comp 0 hc hd)
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun u => extChartAt (𝓡 n) (η 0) (η u)) 0 = _ at heq
  rw [hv.deriv] at heq
  change v = (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (η 0)) (η 0))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1) at heq
  have hv' : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1 = v := by
    rw [mfderiv_extChartAt_self] at heq
    exact heq.symm
  have hcβ := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
    (show η 0 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) β).source by
      simpa only [extChartAt_source] using hβ)).mdifferentiableAt (by simp)
  have hdβ := congrArg (fun L => L 1) (mfderiv_comp 0 hcβ hd)
  rw [mfderiv_eq_fderiv] at hdβ
  change deriv (fun u => extChartAt (𝓡 n) β (η u)) 0 = _ at hdβ
  change deriv (fun u => extChartAt (𝓡 n) β (η u)) 0 =
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) β) (η 0))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1) at hdβ
  rw [hv'] at hdβ
  rw [← hdβ]
  exact (hη.aQV h0 β hβ).1
theorem obT [T2Space M]
    {g : RiemannianMetric n M} {η : ℝ → M} {δ : ℝ}
    (hδ : 0 < δ) (hη : g.og η (Ioo (-δ) δ)) {β : M}
    (hβ : η 0 ∈ (extChartAt (𝓡 n) β).source) :
    ∃ ĉ : ℝ → Qa ℝ (Fin n), Qn ℝ 3 ĉ ∧
      ĉ =ᶠ[𝓝 (0 : ℝ)] ((extChartAt (𝓡 n) β) ∘ η) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ (extChartAt (𝓡 n) β).source := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_iff_pos.mpr hδ, hδ⟩
  have hs := (hη.contMDiffAt h0).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source β).mem_nhds hβ)
  obtain ⟨l, r, obU, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds h0) hs)
  have hsm : Qj ℝ 3 ((extChartAt (𝓡 n) β) ∘ η) (Ioo l r) := by
    intro t ht
    exact ((crr (aVh hη (hsub ht).1)
      (hsub ht).2).of_le (show (3 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  obtain ⟨ĉ, V, hĉ, hV, h0V, _, heq⟩ :=
    kU3 hsm obU.1 le_rfl obU.2
  refine ⟨ĉ, hĉ, ?_, hs⟩
  filter_upwards [hV.mem_nhds (h0V ⟨le_rfl, le_rfl⟩)] with s hs using heq hs
end PoincareMT.Conjugate.Realization
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
open Set Metric
open scoped Manifold Topology ContDiff
noncomputable section
namespace PoincareMT.Conjugate.Realization
variable {E : Type*} [Qd E] [Qk ℝ E]
  {H : Type*} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qe H M]
theorem jnK {γ : ℝ → M} {O : Set ℝ} {a b : ℝ}
    (hab : a < b) (hO : IsOpen O) (hKO : Icc a b ⊆ O) (hγ : ContinuousOn γ O) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (α : ℕ → M) (r : ℝ),
      0 < N ∧ 0 < r ∧ τ 0 = a ∧ τ N = b ∧
      (∀ i, τ i < τ (i + 1)) ∧
      (∀ i ≤ N, τ i ∈ Icc a b) ∧
      (∀ i < N, ∀ t ∈ Icc (τ i - r) (τ (i + 1) + r),
        t ∈ O ∧ γ t ∈ (chartAt H (α i)).source ∧
          extChartAt I (α i) (γ t) ∈ (extChartAt I (α i)).target) := by
  classical
  have dOj : Nonempty M := ⟨γ a⟩
  set c : M → Set ℝ := fun x => O ∩ γ ⁻¹' (chartAt H x).source with hc
  have bHx : ∀ x : M, IsOpen (c x) := fun x =>
    hγ.isOpen_inter_preimage hO (chartAt H x).open_source
  have hcover : Icc a b ⊆ ⋃ x : M, c x := fun t ht =>
    mem_iUnion.2 ⟨γ t, hKO ht, mem_chart_source H (γ t)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc bHx hcover
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (b - a) / δ)
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have aF8 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at hN
      have hpos : 0 < 4 * (b - a) / δ := by positivity
      linarith
    · exact h0
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast aF8
  have bg0 : (N : ℝ) ≠ 0 := ne_of_gt hNR
  set h : ℝ := (b - a) / N with hh
  have bxO : 0 < h := by rw [hh]; positivity
  have hNb : (N : ℝ) * h = b - a := by rw [hh]; field_simp
  have hhδ : h < δ / 4 := by
    have h4 : 4 * (b - a) < δ * N := by
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    rw [hh, div_lt_iff₀ hNR]
    nlinarith [h4]
  set τ : ℕ → ℝ := fun i => a + i * h with gqw
  set r : ℝ := δ / 4 with hr
  have hrpos : 0 < r := by rw [hr]; linarith
  have hτ0 : τ 0 = a := by simp [gqw]
  have hτN : τ N = b := by
    simp only [gqw]
    linarith [hNb]
  have gqx : ∀ i, τ i < τ (i + 1) := by
    intro i
    simp only [gqw]
    push_cast
    nlinarith [bxO]
  have fce : ∀ i ≤ N, τ i ∈ Icc a b := by
    intro i hi
    have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    constructor
    · have : 0 ≤ (i : ℝ) * h := by positivity
      simp only [gqw]; linarith
    · have : (i : ℝ) * h ≤ (N : ℝ) * h := by nlinarith [bxO]
      simp only [gqw]; linarith
  have hex : ∀ i : ℕ, ∃ x : M, i < N → ball (τ i) δ ⊆ c x := by
    intro i
    by_cases hi : i < N
    · obtain ⟨x, hx⟩ := hball (τ i) (fce i hi.le)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary M, fun hc => absurd hc hi⟩
  choose α hα using hex
  refine ⟨N, τ, α, r, aF8, hrpos, hτ0, hτN, gqx, fce, ?_⟩
  intro i hi t ht
  have hstep : τ (i + 1) = τ i + h := by
    simp only [gqw]; push_cast; ring
  have bxE : t ∈ ball (τ i) δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨ht1, ht2⟩ := ht
    rw [hstep] at ht2
    constructor
    · rw [hr] at ht1; linarith
    · rw [hr] at ht2; linarith
  have hmem : t ∈ c (α i) := hα i hi bxE
  refine ⟨hmem.1, hmem.2, ?_⟩
  exact (extChartAt I (α i)).map_source (by rw [extChartAt_source]; exact hmem.2)
theorem twt {γ : ℝ → M} {O : Set ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hO : IsOpen O) (hKO : Icc a b ⊆ O)
    (hγ : ContinuousOn γ O) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (α : ℕ → M) (r : ℝ) (k : ℕ),
      0 < N ∧ 0 < r ∧ τ 0 = a ∧ τ N = b ∧
      0 < k ∧ k < N ∧ τ k = c ∧
      (∀ i, τ i < τ (i + 1)) ∧
      (∀ i ≤ N, τ i ∈ Icc a b) ∧
      (∀ i < N, ∀ t ∈ Icc (τ i - r) (τ (i + 1) + r),
        t ∈ O ∧ γ t ∈ (chartAt H (α i)).source ∧
          extChartAt I (α i) (γ t) ∈ (extChartAt I (α i)).target) := by
  have obZ : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb.le
  have ob0 : Icc c b ⊆ Icc a b := Icc_subset_Icc hac.le le_rfl
  obtain ⟨N₁, τ₁, α₁, r₁, hN₁, hr₁, twu, ob1, hmono₁, dx5, twv⟩ :=
    jnK (I := I) hac hO (obZ.trans hKO) hγ
  obtain ⟨N₂, τ₂, α₂, r₂, hN₂, hr₂, tww, twx, hmono₂, eJi, twy⟩ :=
    jnK (I := I) hcb hO (ob0.trans hKO) hγ
  let τ : ℕ → ℝ := fun i => if i ≤ N₁ then τ₁ i else τ₂ (i - N₁)
  let α : ℕ → M := fun i => if i < N₁ then α₁ i else α₂ (i - N₁)
  have hτ_le : ∀ i, i ≤ N₁ → τ i = τ₁ i := by
    intro i hi; exact if_pos hi
  have fcf : ∀ i, N₁ ≤ i → τ i = τ₂ (i - N₁) := by
    intro i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · rw [← heq, hτ_le N₁ le_rfl, ob1, Nat.sub_self, tww]
    · exact if_neg (by omega)
  have fcg : ∀ i, i < N₁ → α i = α₁ i := by
    intro i hi; exact if_pos hi
  have twz : ∀ i, N₁ ≤ i → α i = α₂ (i - N₁) := by
    intro i hi; exact if_neg (by omega)
  refine ⟨N₁ + N₂, τ, α, min r₁ r₂, N₁, by omega, lt_min hr₁ hr₂,
    (hτ_le 0 (Nat.zero_le _)).trans twu, ?_, hN₁, by omega,
    (hτ_le N₁ le_rfl).trans ob1, ?_, ?_, ?_⟩
  · rw [fcf (N₁ + N₂) (Nat.le_add_right _ _), Nat.add_sub_cancel_left, twx]
  · intro i
    by_cases h : i + 1 ≤ N₁
    · rw [hτ_le i (by omega), hτ_le (i + 1) h]
      exact hmono₁ i
    · rw [fcf i (by omega), fcf (i + 1) (by omega)]
      have heq : i + 1 - N₁ = (i - N₁) + 1 := by omega
      rw [heq]
      exact hmono₂ (i - N₁)
  · intro i hi
    by_cases h : i ≤ N₁
    · rw [hτ_le i h]
      exact obZ (dx5 i h)
    · rw [fcf i (by omega)]
      exact ob0 (eJi (i - N₁) (by omega))
  · intro i hi t ht
    by_cases h : i < N₁
    · rw [hτ_le i h.le, hτ_le (i + 1) h] at ht
      rw [fcg i h]
      exact twv i h t ⟨by linarith [ht.1, min_le_left r₁ r₂],
        by linarith [ht.2, min_le_left r₁ r₂]⟩
    · have e2 : τ (i + 1) = τ₂ ((i - N₁) + 1) := by
        rw [fcf (i + 1) (by omega)]
        congr 1; omega
      rw [fcf i (by omega), e2] at ht
      rw [twz i (by omega)]
      exact twy (i - N₁) (by omega) t ⟨by linarith [ht.1, min_le_right r₁ r₂],
        by linarith [ht.2, min_le_right r₁ r₂]⟩
end PoincareMT.Conjugate.Realization
end
end
section
noncomputable section
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem txv
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n))
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (f x))
    (hP : ∀ u v, g.inner (f x) (P u) (P v) = inner ℝ u v) :
    g.zR f x =
      |(P.symm.toContinuousLinearMap.comp (mfderiv (𝓡 n) (𝓡 n) f x)).det| := by
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    P.symm.toContinuousLinearMap.comp (mfderiv (𝓡 n) (𝓡 n) f x)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hpair (u v : Qa ℝ (Fin n)) :
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x v) = inner ℝ (A u) (A v) := by
    simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      P.apply_symm_apply] using! hP (A u) (A v)
  have acN : Matrix.of (fun i j : Fin n => g.inner (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x (b i)) (mfderiv (𝓡 n) (𝓡 n) f x (b j))) =
      Matrix.gram ℝ (fun i => A (b i)) := by
    ext i j
    exact hpair (b i) (b j)
  change Real.sqrt _ = |A.det|
  rw [acN]
  erw [← A.toLinearMap.normDet_sq_eq_det_gram b,
    A.toLinearMap.normDet_eq_abs_det]
  simp only [ContinuousLinearMap.det, RCLike.ofReal_real_eq_id, id_eq,
    Real.sqrt_sq_eq_abs, abs_abs]
theorem tvq
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n))
    (P : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (f x))
    (hP : ∀ u v, g.inner (f x) (P u) (P v) = inner ℝ u v)
    {t : ℝ} (ht : 0 ≤ t) :
    |(t • (P.symm.toContinuousLinearMap.comp (mfderiv (𝓡 n) (𝓡 n) f x))).det| =
      t ^ n * g.zR f x := by
  rw [g.txv f x P hP]
  simp only [TangentSpace]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, abs_mul, abs_pow, abs_of_nonneg ht]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ContinuousLinearMap.det]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
private theorem txx
    {E ι : Type*} [Qd E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ v, 0 ≤ B v v) (htrace : (∑ i, B (b i) (b i)) = 0) (v : E) :
    B v v = 0 := by
  have jU (u w : E) : B u w =
      ∑ i, ∑ j, B (b i) (b j) * inner ℝ (b i) u * inner ℝ (b j) w := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have afR (w : ι → ℝ) :
      0 ≤ ∑ i, ∑ j, B (b i) (b j) * w i * w j := by
    let z := b.repr.symm (WithLp.toLp 2 w)
    have hz := hB z
    rw [jU] at hz
    have azW (i) : inner ℝ (b i) z = w i := by
      rw [← b.repr_apply_apply]
      exact congrFun (congrArg WithLp.ofLp (b.repr.apply_symm_apply (WithLp.toLp 2 w))) i
    simpa only [azW] using hz
  have h := Poincare.LinearAlgebra.jft
    (fun i j => B (b i) (b j)) afR (fun i => inner ℝ (b i) v)
  rw [← jU, htrace, zero_mul] at h
  exact le_antisymm h (hB v)
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kVi
    (D : aO g) (x : M) (yZ : D.aaO x)
    (v : Qb (𝓡 n) x) : 0 ≤ D.e4 x v v := by
  unfold e4
  exact Finset.sum_nonneg fun i _ =>
    D.aLF x yZ v _
theorem txy
    [T2Space M]
    (D : aO g) (x : M) (yZ : D.aaO x)
    (hscalar : D.aF x = 0) (v : Qb (𝓡 n) x) :
    D.e4 x v v = 0 := by
  have m5 := D.kVi x yZ
  have j4 := D.nQg x m5 v
  rw [hscalar, zero_mul] at j4
  exact le_antisymm j4 (m5 v)
theorem txz
    [T2Space M]
    (D : aO g) (x : M) (yZ : D.aaO x)
    (hscalar : D.aF x = 0) (u v : Qb (𝓡 n) x) :
    D.jW x u v u v = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply txx
    (g.orthonormalBasis x) (D.a3N x v v)
  · intro w
    exact D.aLF x yZ w v
  · simp only [bEt]
    have hswap (w : Qb (𝓡 n) x) :
        D.jW x w v w v = D.jW x v w v w := by
      rw [D.awa, D.ayW, neg_neg]
    simp_rw [hswap]
    exact D.txy
      x yZ hscalar v
theorem txA
    [T2Space M]
    (D : aO g) (x : M) (yZ : D.aaO x)
    (hscalar : D.aF x = 0) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = 0 := by
  have hself :=
    D.txz
      x yZ hscalar
  have hrad (a b c : Qb (𝓡 n) x) : D.jW x a b c b = 0 := by
    have hsym := D.kUW x a b c
    rw [g.symm x a] at hsym
    change D.jW x a b c b = D.jW x c b a b at hsym
    have h := hself (a + c) b
    simp only [D.ceb, D.cx2] at h
    rw [hself a b, hself c b, ← hsym] at h
    linarith
  have mD (a b c d : Qb (𝓡 n) x) :
      D.jW x a b d c + D.jW x a c d b = 0 := by
    have h := hrad a (b + c) d
    simp only [D.cki, D.b8Z] at h
    rw [hrad a b d, hrad a c d] at h
    linarith
  have h := congrArg (fun y => g.inner x y w) (D.hi5 x u v z)
  simp only [map_add, add_apply, map_zero, zero_apply] at h
  change D.jW x u v w z + D.jW x v z w u +
    D.jW x z u w v = 0 at h
  have h1 := mD v u z w
  have h2 := mD z v u w
  rw [D.awa x v u w z] at h1
  rw [D.awa x z v w u] at h2
  linarith
end PoincareMT.aO
end
end
