/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PoincareCore.Part135
import PoincareCore.Part136
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => MeasurableSpace
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContMDiffOn
local notation:max "Qo" => HasDerivWithinAt
local notation:max "Qp" => BorelSpace
local notation:max "Qq" => Continuous
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => HasCompactSupport
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => IsLocalDiffeomorph
local notation:max "Qx" => TendstoUniformlyOn
local notation:max "Qy" => ContDiff
local notation:max "Qz" => MDifferentiableAt
local notation:max "Ja" => HasDerivAt
local notation:max "Jb" => IsContinuousRiemannianBundle
local notation:max "Jc" => Diffeomorph
local notation:max "Jd" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe v
namespace Poincare.Topology
private abbrev E := Qa Real (Fin 3)
variable {X : Type} [Qc X]
def c6Z (e : Qf X E) (a b : Fin 3 → Real) : Set X :=
  e.source ∩ e ⁻¹' bZj a b
theorem gkn (e : Qf X E) (a b : Fin 3 → Real) :
    IsOpen (c6Z e a b) :=
  e.isOpen_inter_preimage (adHp a b)
theorem aeUD (e : Qf X E) (a b : Fin 3 → Real)
    (hB : bZj a b ⊆ e.target) :
    e '' c6Z e a b = bZj a b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    refine ⟨e.symm y, ⟨e.map_target (hB hy), ?_⟩, e.right_inv (hB hy)⟩
    change e (e.symm y) ∈ bZj a b
    rw [e.right_inv (hB hy)]
    exact hy
def aeUE (e : Qf X E) (a b : Fin 3 → Real)
    (hB : bZj a b ⊆ e.target) :
    c6Z e a b ≃ₜ bZj a b :=
  e.homeomorphOfImageSubsetSource inter_subset_left (aeUD e a b hB)
theorem aeUF (e : Qf X E)
    (a b c d : Fin 3 → Real) :
    c6Z e a b ∩ c6Z e c d =
      c6Z e (fun i => max (a i) (c i)) (fun i => min (b i) (d i)) := by
  dsimp only [c6Z]
  rw [← r06]
  ext x
  simp only [mem_inter_iff, mem_preimage]
  tauto
def emq {I : Type v} (e : Qf X E)
    (s : Finset I) (a b : I → Fin 3 → Real) : Set X :=
  ⋃ i ∈ s, c6Z e (a i) (b i)
theorem jdw {I : Type v}
    (e : Qf X E) (s : Finset I) (a b : I → Fin 3 → Real) :
    IsOpen (emq e s a b) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => gkn e (a i) (b i)
def g5G (e : Qf X E) (W : Set X) :=
  {p : (Fin 3 → Real) × (Fin 3 → Real) // bZj p.1 p.2 ⊆ e '' W}
def fB7 (e : Qf X E) (W : Set X)
    (s : Finset (g5G e W)) : Set X :=
  emq e s (fun p => p.1.1) (fun p => p.1.2)
theorem smJ (e : Qf X E) (W : Set X)
    (s : Finset (g5G e W)) :
    IsOpen (fB7 e W s) :=
  jdw e s _ _
theorem aeUG (e : Qf X E)
    (W : Set X) (hWs : W ⊆ e.source) (s : Finset (g5G e W)) :
    fB7 e W s ⊆ W := by
  intro x hx
  obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx
  obtain ⟨y, hyW, hy⟩ := p.2 hp.2
  have hyx : y = x := e.injOn (hWs hyW) hp.1 hy
  exact hyx ▸ hyW
theorem smK (e : Qf X E) (W : Set X)
    {s t : Finset (g5G e W)} (hst : s ⊆ t) :
    fB7 e W s ⊆ fB7 e W t := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨p, hst hp, hx⟩
theorem aeUH (e : Qf X E) (W : Set X) :
    Directed (fun A B : Set X => A ⊆ B) (fB7 e W) := by
  classical
  intro s t
  exact ⟨s ∪ t, smK e W Finset.subset_union_left,
    smK e W Finset.subset_union_right⟩
theorem aeUI (e : Qf X E)
    (W : Set X) (hW : IsOpen W) (hWs : W ⊆ e.source) :
    (⋃ s, fB7 e W s) = W := by
  classical
  apply Set.Subset.antisymm
  · exact iUnion_subset (aeUG e W hWs)
  · intro x hx
    have himage : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWs
    obtain ⟨a, b, hxab, eyQ⟩ := adHu himage ⟨x, hx, rfl⟩
    let p : g5G e W := ⟨(a, b), eyQ⟩
    refine mem_iUnion.mpr ⟨{p}, mem_iUnion₂.mpr ⟨p, Finset.mem_singleton_self p, ?_⟩⟩
    exact ⟨hWs hx, hxab⟩
section aeUJ
variable [T2Space X] [RegularSpace X] [Jd X]
  (hDX : ∀ L : Set X, Qm L → aTK L 3)
  (aln : ∀ x : X, aiG ({x} : Set X) 3)
  (avN : ∀ x : X, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
    ∃ c : aiG B 3, ∀ y : X, ∀ hy : y ∈ B,
      ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
private theorem kE7 {U V : Set X}
    (h : U = V) (hU : IsOpen U) (hV : IsOpen V)
    (a85 : cv5 hDX aln avN U hU) :
    cv5 hDX aln avN V hV := by
  subst V
  exact a85
private theorem aeUK
    (e : Qf X E)
    (agg : ∀ (a b : Fin 3 → Real), bZj a b ⊆ e.target →
      cv5 hDX aln avN (c6Z e a b)
        (gkn e a b))
    {I : Type v} (s : Finset I) (a b : I → Fin 3 → Real)
    (hB : ∀ i, bZj (a i) (b i) ⊆ e.target) :
    cv5 hDX aln avN (emq e s a b)
      (jdw e s a b) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
      simpa only [emq, Finset.notMem_empty,
        iUnion_of_empty, iUnion_empty] using smE hDX aln avN
  | @insert i s hi ih =>
      let a' : I → Fin 3 → Real := fun j k => max (a i k) (a j k)
      let b' : I → Fin 3 → Real := fun j k => min (b i k) (b j k)
      have hB' : ∀ j, bZj (a' j) (b' j) ⊆ e.target := by
        intro j
        change bZj (fun k => max (a i k) (a j k))
          (fun k => min (b i k) (b j k)) ⊆ e.target
        rw [← r06]
        exact Set.inter_subset_left.trans (hB i)
      have hI : c6Z e (a i) (b i) ∩ emq e s a b =
          emq e s a' b' := by
        simp only [emq, inter_iUnion₂,
          aeUF, a', b']
      have hIP := kE7 hDX aln avN hI.symm
        (jdw e s a' b')
        ((gkn e (a i) (b i)).inter
          (jdw e s a b)) (ih a' b' hB')
      have hP := qAN hDX aln avN
        (c6Z e (a i) (b i)) (emq e s a b)
        (gkn e (a i) (b i))
        (jdw e s a b)
        (agg (a i) (b i) (hB i)) (ih a b hB) hIP
      have hS : c6Z e (a i) (b i) ∪ emq e s a b =
          emq e (insert i s) a b := by
        simp only [emq, Finset.set_biUnion_insert]
      exact kE7 hDX aln avN hS _ _ hP
theorem zYj
    (iJG : ∀ x : X, ∃ g : Int ≃ₗ[Int]
      aiG ({x} : Set X) 3, g 1 = aln x)
    (e : Qf X E)
    (W : Set X) (hW : IsOpen W) (hWs : W ⊆ e.source) :
    cv5 hDX aln avN W hW := by
  have agg (a b : Fin 3 → Real) (hB : bZj a b ⊆ e.target) :
      cv5 hDX aln avN (c6Z e a b)
        (gkn e a b) := by
    rcases (bZj a b).eq_empty_or_nonempty with hempty | hn
    · have he : c6Z e a b = ∅ := by
        simp only [c6Z, hempty, preimage_empty, inter_empty]
      exact kE7 hDX aln avN he.symm isOpen_empty
        (gkn e a b) (smE hDX aln avN)
    · exact aeTJ hDX aln avN iJG
        (c6Z e a b) (gkn e a b)
        ((aeUE e a b hB).trans
          (adHt a b hn))
  have agz (s : Finset (g5G e W)) :
      cv5 hDX aln avN (fB7 e W s)
        (smJ e W s) := by
    apply aeUK hDX aln avN e agg s
      (fun p => p.1.1) (fun p => p.1.2)
    intro p y hy
    obtain ⟨x, hxW, rfl⟩ := p.2 hy
    exact e.map_source (hWs hxW)
  have hP := aeTm hDX aln avN
    (fB7 e W) (smJ e W)
    (aeUH e W) agz
  exact kE7 hDX aln avN
    (aeUI e W hW hWs) _ hW hP
end aeUJ
end Poincare.Topology
end
end
section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
universe u v
namespace PoincareMT.cgR
open aw8 (Coefficients)
section LinearAlgebra
variable {V iota : Type*} [Qh V] [InnerProductSpace ℝ V] [Fintype iota]
def encode (F : iota → V) : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] Coefficients iota where
  toFun h := WithLp.toLp 2 (fun ab : iota × iota => h (F ab.1) (F ab.2))
  map_add' h k := by ext ab; rfl
  map_smul' c h := by ext ab; rfl
@[simp] theorem adYW (F : iota → V) (h : V →L[ℝ] V →L[ℝ] ℝ)
    (a b : iota) : encode F h (a, b) = h (F a) (F b) := rfl
def r7U (F : iota → V) : Coefficients iota →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) where
  toFun C := ∑ ab : iota × iota,
    C ab • (innerSL ℝ (F ab.1)).smulRight (innerSL ℝ (F ab.2))
  map_add' C D := by
    ext v w
    simp only [PiLp.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib]
  map_smul' c C := by
    simp only [PiLp.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul, RingHom.id_apply]
def decode (F : iota → V) (C : Coefficients iota) : V →L[ℝ] V →L[ℝ] ℝ :=
  r7U F C
theorem g3f (F : iota → V) (C : Coefficients iota) (v w : V) :
    decode F C v w = ∑ ab : iota × iota,
      C ab * inner ℝ (F ab.1) v * inner ℝ (F ab.2) w := by
  change (∑ ab : iota × iota,
    C ab • (innerSL ℝ (F ab.1)).smulRight (innerSL ℝ (F ab.2))) v w = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, mul_assoc]
theorem decode_encode (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (h : V →L[ℝ] V →L[ℝ] ℝ) : decode F (encode F h) = h := by
  ext v w
  rw [g3f, Fintype.sum_prod_type]
  have hleft : h v w = ∑ a, inner ℝ (F a) v * h (F a) w := by
    calc
      h v w = h (∑ a, inner ℝ (F a) v • F a) w := by rw [hF v]
      _ = _ := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hleft]
  apply Finset.sum_congr rfl
  intro a _
  have hright : h (F a) w = ∑ b, inner ℝ (F b) w * h (F a) (F b) := by
    calc
      h (F a) w = h (F a) (∑ b, inner ℝ (F b) w • F b) := by rw [hF w]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [hright, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [adYW]
  ring
def projection (F : iota → V) : Coefficients iota →L[ℝ] Coefficients iota :=
  ((encode F).comp (r7U F)).toContinuousLinearMap
theorem projection_apply (F : iota → V) (C : Coefficients iota) (ab : iota × iota) :
    projection F C ab = ∑ cd : iota × iota,
      C cd * inner ℝ (F cd.1) (F ab.1) * inner ℝ (F cd.2) (F ab.2) :=
  g3f F C (F ab.1) (F ab.2)
theorem r7V (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (h : V →L[ℝ] V →L[ℝ] ℝ) : projection F (encode F h) = encode F h := by
  change encode F (decode F (encode F h)) = encode F h
  rw [decode_encode F hF]
theorem adYX (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v) (C : Coefficients iota) :
    projection F (projection F C) = projection F C :=
  r7V F hF (decode F C)
theorem kAY (C D : Coefficients iota) :
    inner ℝ C D = ∑ ab : iota × iota, C ab * D ab := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro ab _
  change D ab * C ab = C ab * D ab
  exact mul_comm _ _
theorem r7R (F : iota → V) (C D : Coefficients iota) :
    inner ℝ (projection F C) D = inner ℝ C (projection F D) := by
  rw [kAY, kAY]
  simp_rw [projection_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  apply Finset.sum_congr rfl
  intro cd _
  simp only [real_inner_comm]
  ring
theorem adYY (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v) (C : Coefficients iota) :
    ‖projection F C‖ ≤ ‖C‖ := by
  have heq : ‖projection F C‖ ^ 2 = inner ℝ C (projection F C) := by
    rw [← real_inner_self_eq_norm_sq, r7R, adYX F hF]
  have hbound := real_inner_le_norm C (projection F C)
  by_cases hzero : ‖projection F C‖ = 0
  · rw [hzero]
    exact norm_nonneg C
  · have hpos : 0 < ‖projection F C‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith
theorem adYZ (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v) : ‖projection F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro C
  simpa only [one_mul] using adYY F hF C
theorem adY0 (F : iota → V) (C : Coefficients iota)
    (hC : ∀ a b, C (a, b) = C (b, a)) (v w : V) :
    decode F C v w = decode F C w v := by
  rw [g3f, g3f, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hC b a]
  ring
end LinearAlgebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
def c1N (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M)) (x : M)
    (C : Coefficients iota) : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  decode (fun a => F a x) C
theorem fjc (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M)) (x : M)
    (C : Coefficients iota) (v w : Qb (𝓡 n) x) :
    c1N g F x C v w = ∑ ab : iota × iota,
      C ab * g.inner x (F ab.1 x) v * g.inner x (F ab.2 x) w := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact g3f (fun a => F a x) C v w
theorem ilp (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (h : aw8.alv (n := n) (M := M)) (x : M) :
    c1N g F x (aw8.probes F h x) = h x := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact decode_encode (fun a => F a x) (hF x) (h x)
def cNw (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M)) (x : M) :
    Coefficients iota →L[ℝ] Coefficients iota :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  projection (fun a => F a x)
theorem adYQ (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M)) (x : M)
    (C : Coefficients iota) (a b : iota) :
    cNw g F x C (a, b) = c1N g F x C (F a x) (F b x) := rfl
theorem r7T (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (h : aw8.alv (n := n) (M := M)) (x : M) :
    cNw g F x (aw8.probes F h x) = aw8.probes F h x := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact r7V (fun a => F a x) (hF x) (h x)
theorem adYR (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (x : M) : ‖cNw g F x‖ ≤ 1 := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact adYZ (fun a => F a x) (hF x)
end PoincareMT.cgR
end
end
section
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Set
open scoped Topology Manifold ContDiff
universe u v
namespace PoincareMT.r71
open aw8 aUD c1L
  nzv jtN b99
  jvo
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qi M] [Qp M] [T2Space M] [CompactSpace M]
  {iota : Type v} [Fintype iota]
variable (g : RiemannianMetric n M) (F : iota → akQ (n := n) (M := M))
  (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
    (∑ i, g.inner x (F i x) v • F i x) = v)
  {d : a6P (n := n) (M := M)} (L : aXl d)
include g hF L
theorem adZf {S : Set (Lp ℝ 2 d.measure)} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ u ∈ S, ∃ f : M → ℝ,
      ∃ hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f, ∃ hfLp : MemLp f 2 d.measure,
      ∃ bRA : ∀ i, MemLp (ae1 (F i) f) 2 d.measure,
      u = hfLp.toLp f ∧
        ‖hfLp.toLp f‖ ^ 2 +
          (∑ i, ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2) ≤ R ^ 2) :
    TotallyBounded S := by
  classical
  apply nzs
    (fun a => L.aVO a) L.fRB
  · intro a
    obtain ⟨C, hC, awQ⟩ := r72 g F hF
      a.val.1.val (L.b1L a)
      (fun x => by rw [abs_of_nonneg (L.weight_nonneg a x)]; exact L.i9t a x)
      (L.bI7 a) (L.bvT a)
      (L.eRG a) (L.aKS a).measurableSet
      (L.db3 a) (L.ilc a)
      (L.doQ a) (L.d9F a)
    apply ori (L.o5N a)
      (R := ‖L.aVO a‖ * R) (D := (C + 1) * R)
      (mul_nonneg (by linarith) hR)
    · rintro u ⟨v, hv, rfl⟩
      obtain ⟨f, hf, hfLp, bRA, rfl, zQ⟩ := hS v hv
      have hvR : ‖hfLp.toLp f‖ ≤ R := by
        apply (sq_le_sq₀ (norm_nonneg _) hR).mp
        have hsum : 0 ≤ ∑ i, ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        linarith
      exact ((L.aVO a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hvR (norm_nonneg _))
    · rintro u ⟨v, hv, rfl⟩
      obtain ⟨f, hf, hfLp, bRA, rfl, zQ⟩ := hS v hv
      have hprod : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => L.weight a x * f x) :=
        (L.b1L a).mul hf
      refine ⟨bse a.val.1.val (fun x => L.weight a x * f x),
        (gh7 a.val.1.val hprod (L.bI7 a)
          (L.bvT a) (L.gh8 a f)).of_le (by simp),
        L.kA1 a hf, ?_, ?_, L.nzu a hf hfLp, ?_⟩
      · exact r73 a.val.1.val hprod
          (L.bI7 a) (L.bvT a) (L.gh8 a f)
      · intro z hz
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hz (fjg a.val.1.val
          (L.bI7 a) (L.bvT a)
          (L.gh8 a f) h)
      · calc
          _ ≤ C * (‖hfLp.toLp f‖ ^ 2 +
              ∑ i, ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2) :=
            awQ f hf hfLp bRA
          _ ≤ C * R ^ 2 := mul_le_mul_of_nonneg_left zQ hC
          _ ≤ ((C + 1) * R) ^ 2 := by
            nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg R),
              mul_nonneg hC (sq_nonneg R), sq_nonneg R]
  · intro u hu
    obtain ⟨f, hf, hfLp, bRA, rfl, zQ⟩ := hS u hu
    exact L.adZe f hf hfLp
end PoincareMT.r71
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
open PoincareMT Filter
open scoped ContDiff Topology Manifold Bundle InnerProductSpace
namespace Poincare.Geometry.avP.aIX
private abbrev E (k : ℕ) := Qa ℝ (Fin k)
variable {m : ℕ} {L M : Type*} [Qc L] [Qc M]
  [Qd (E (m + 1)) L] [Qe (𝓡 (m + 1)) ∞ L]
  [Qd (E (m + 2)) M] [Qe (𝓡 (m + 2)) ∞ M]
structure syU
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    (f : L → M) (x : L)
    (hf : Qg (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b)) where
  gE : RiemannianMetric (m + 2) (E (m + 2))
  D : aO gE
  hE : RiemannianMetric (m + 1) (E (m + 1))
  D' : aO hE
  a8A : ∀ᶠ y in 𝓝 (extChartAt (𝓡 (m + 2)) (f x) (f x)), ∀ a b,
    gE.inner y a b =
      g.inner ((extChartAt (𝓡 (m + 2)) (f x)).symm y)
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
          (extChartAt (𝓡 (m + 2)) (f x)).symm y a)
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
          (extChartAt (𝓡 (m + 2)) (f x)).symm y b)
  gkB : ∀ᶠ y in 𝓝 (extChartAt (𝓡 (m + 1)) x x), ∀ a b,
    hE.inner y a b =
      h.inner ((extChartAt (𝓡 (m + 1)) x).symm y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm y a)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm y b)
  kGv : ∀ᶠ y in 𝓝 (extChartAt (𝓡 (m + 1)) x x), ∀ a b,
    hE.inner y a b =
      gE.inner (a6i (m := m + 1) (n := m + 2) f x y)
        (fderiv ℝ (a6i (m := m + 1) (n := m + 2) f x) y a)
        (fderiv ℝ (a6i (m := m + 1) (n := m + 2) f x) y b)
noncomputable def bxi
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : Qg (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b)) :
    syU g h f x hf d7 := by
  have hex := kHU g h hf x d7
  let gE := Classical.choose hex
  have nON := Classical.choose_spec hex
  let D := Classical.choose nON
  have nOO := Classical.choose_spec nON
  let hE := Classical.choose nOO
  have nOP := Classical.choose_spec nOO
  let D' := Classical.choose nOP
  have kHV := Classical.choose_spec nOP
  exact ⟨gE, D, hE, D', kHV.1, kHV.2.1, kHV.2.2⟩
noncomputable def eHx
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : Qg (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : Qb (𝓡 (m + 2)) (f x)) :
    Qb (𝓡 (m + 1)) x →ₗ[ℝ] Qb (𝓡 (m + 1)) x := by
  let R := bxi g h hf x d7
  let c := extChartAt (𝓡 (m + 1)) x
  let d := extChartAt (𝓡 (m + 2)) (f x)
  let F := a6i (m := m + 1) (n := m + 2) f x
  exact (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm (c x)).toLinearMap.comp
    ((biu R.D R.D' F (c x)
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N)).comp
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c x).toLinearMap)
noncomputable def kGu
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : Qg (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : Qb (𝓡 (m + 2)) (f x)) :
    Qb (𝓡 (m + 1)) x →ₗ[ℝ] Qb (𝓡 (m + 1)) x :=
  eHx g h hf x d7 (-N)
private theorem nOQ
    (x : L) (z : E (m + 1)) :
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (extChartAt (𝓡 (m + 1)) x) x
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm
          (extChartAt (𝓡 (m + 1)) x x) z) = z := by
  have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := 𝓡 (m + 1)) (mem_extChartAt_target x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hp : (extChartAt (𝓡 (m + 1)) x).symm
      ((extChartAt (𝓡 (m + 1)) x) x) = x :=
    (extChartAt (𝓡 (m + 1)) x).left_inv (mem_extChartAt_source x)
  rw [hp] at hi
  exact congrArg (fun L => L z) hi
theorem g6j
    (x : M) (w : Qb (𝓡 (m + 2)) x) :
    mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
        (extChartAt (𝓡 (m + 2)) x).symm
        (extChartAt (𝓡 (m + 2)) x x)
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
          (extChartAt (𝓡 (m + 2)) x) x w) = w := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 (m + 2)) (mem_extChartAt_source x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  exact congrArg (fun L => L w) hi
theorem nMC
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x))
    (hN : g.inner (f x) N N = 1) :
    let R := bxi g h hf x d7
    R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
      (extChartAt (𝓡 (m + 1)) x x))
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
        (extChartAt (𝓡 (m + 2)) (f x)) (f x) N)
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
        (extChartAt (𝓡 (m + 2)) (f x)) (f x) N) = 1 := by
  let R := bxi g h hf x d7
  let c := extChartAt (𝓡 (m + 2)) (f x)
  let y := c (f x)
  have hp : c.symm y = f x := c.left_inv (mem_extChartAt_source (f x))
  have hFx : a6i (m := m + 1) (n := m + 2) f x
      (extChartAt (𝓡 (m + 1)) x x) = c (f x) := by
    unfold a6i
    rw [(extChartAt (𝓡 (m + 1)) x).left_inv (mem_extChartAt_source x)]
  dsimp only
  rw [hFx]
  rw [R.a8A.self_of_nhds]
  rw [g6j, hp]
  exact hN
theorem syV
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (A : W →ₗ[ℝ] W) (P : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V)
    (hPQ : P.comp Q = LinearMap.id) (κ : ℝ)
    (hκ : Module.End.HasEigenvalue A κ) :
    Module.End.HasEigenvalue (Q.comp (A.comp P)) κ := by
  obtain ⟨z, hz⟩ := hκ.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Q z) ?_
  rw [Module.End.hasEigenvector_iff]
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have hP : P (Q z) = z := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        congrArg (fun L => L z) hPQ
    simp only [LinearMap.comp_apply]
    rw [hP, hz.apply_eq_smul]
    simp only [map_smul]
  · intro hQz
    apply hz.2
    have nOR := congrArg (fun L => L z) hPQ
    rw [LinearMap.comp_apply, hQz, map_zero] at nOR
    exact nOR.symm
theorem syW
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W]
    (A : W →ₗ[ℝ] W) (P : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V)
    (hPQ : P.comp Q = LinearMap.id) :
    LinearMap.trace ℝ V (Q.comp (A.comp P)) =
      LinearMap.trace ℝ W A := by
  rw [LinearMap.trace_comp_cycle A Q P]
  change LinearMap.trace ℝ W ((A.comp P).comp Q) = _
  rw [LinearMap.comp_assoc, hPQ, LinearMap.comp_id]
theorem syX
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x)) (κ : ℝ)
    (hκ : let R := bxi g h hf x d7
      Module.End.HasEigenvalue
        (biu R.D R.D'
          (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
            (extChartAt (𝓡 (m + 2)) (f x)) (f x) N)) κ) :
    Module.End.HasEigenvalue (eHx g h hf x d7 N) κ := by
  let R := bxi g h hf x d7
  let c := extChartAt (𝓡 (m + 1)) x
  let d := extChartAt (𝓡 (m + 2)) (f x)
  let F := a6i (m := m + 1) (n := m + 2) f x
  let P := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c x).toLinearMap
  let Q := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm (c x)).toLinearMap
  have hPQ : P.comp Q = LinearMap.id := by
    ext z
    exact nOQ x z
  apply syV
    (biu R.D R.D' F (c x)
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N)) P Q hPQ κ
  simpa only [R, c, d, F] using hκ
theorem syY
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x)) :
    LinearMap.trace ℝ (TangentSpace (𝓡 (m + 1)) x)
        (eHx g h hf x d7 N) =
      let R := bxi g h hf x d7
      LinearMap.trace ℝ (E (m + 1))
        (biu R.D R.D'
          (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
            (extChartAt (𝓡 (m + 2)) (f x)) (f x) N)) := by
  let R := bxi g h hf x d7
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 (m + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (E (m + 1)))
  let c := extChartAt (𝓡 (m + 1)) x
  let d := extChartAt (𝓡 (m + 2)) (f x)
  let F := a6i (m := m + 1) (n := m + 2) f x
  let P := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c x).toLinearMap
  let Q := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm (c x)).toLinearMap
  have hPQ : P.comp Q = LinearMap.id := by
    ext z
    exact nOQ x z
  exact syW
    (biu R.D R.D' F (c x)
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N)) P Q hPQ
theorem syZ
    (g : RiemannianMetric (m + 2) M)
    (h : RiemannianMetric (m + 1) L) (D : aO h)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : E (m + 2)) (hN : let R := bxi g h hf x d7
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) N N = 1)
    (hNT : let R := bxi g h hf x d7
      ∀ a, R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) N
        (fderiv ℝ (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x) a) = 0)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : let R := bxi g h hf x d7
      ∀ a b, R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a a = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) b b = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a b = 0 →
      -K ≤ R.D.oH
        (a6i (m := m + 1) (n := m + 2) f x
          (extChartAt (𝓡 (m + 1)) x x)) a b)
    (j4 : let R := bxi g h hf x d7
      ∀ κ, Module.End.HasEigenvalue
        (biu R.D R.D'
          (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x) N) κ → κ ≤ β)
    (u v : E (m + 1))
    (hu : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u u) = 1)
    (hv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) v v) = 1)
    (huv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u v) = 0) :
    let R := bxi g h hf x d7;
    -K - (bRO ((biu R.D R.D'
      (a6i (m := m + 1) (n := m + 2) f x)
        (extChartAt (𝓡 (m + 1)) x x) N).trace ℝ (E (m + 1))) +
      ((m + 1 : ℕ) : ℝ) * β) * β ≤ D.oH
      ((extChartAt (𝓡 (m + 1)) x).symm
        ((extChartAt (𝓡 (m + 1)) x) x))
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (extChartAt (𝓡 (m + 1)) x).symm
        ((extChartAt (𝓡 (m + 1)) x) x) u)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (extChartAt (𝓡 (m + 1)) x).symm
        ((extChartAt (𝓡 (m + 1)) x) x) v) := by
  let R := bxi g h hf x d7
  let c := extChartAt (𝓡 (m + 1)) x
  let y := c x
  let F := a6i (m := m + 1) (n := m + 2) f x
  have hc : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hinv : ∀ᶠ z in 𝓝 y,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm z).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with z hz
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  have hcu : R.hE.inner y u u = 1 := by
    change R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u u = 1
    exact hu
  have hcv : R.hE.inner y v v = 1 := by
    change R.hE.inner (extChartAt (𝓡 (m + 1)) x x) v v = 1
    exact hv
  have hcuv : R.hE.inner y u v = 0 := by
    change R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u v = 0
    exact huv
  have hF := gkA hf x
  have jU := sy0 R.D R.D' hF
    R.kGv N hN hNT K β hβ aEL j4 u v hcu hcv hcuv
  have hpull := PoincareMT.aO.kHT
    R.D' D hc hinv R.gkB u v
  rw [hpull] at jU
  simpa [R, F, c, y] using jU
theorem syL
    (g : RiemannianMetric (m + 2) M)
    (h : RiemannianMetric (m + 1) L) (D : aO h)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x)) (bnY : E (m + 2))
    (fCx : let R := bxi g h hf x d7
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) bnY bnY = 1)
    (fCy : let R := bxi g h hf x d7
      ∀ a, R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) bnY
        (fderiv ℝ (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x) a) = 0)
    (nOS : bnY =
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
        (extChartAt (𝓡 (m + 2)) (f x)) (f x) N)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : let R := bxi g h hf x d7
      ∀ a b, R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a a = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) b b = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a b = 0 →
      -K ≤ R.D.oH
        (a6i (m := m + 1) (n := m + 2) f x
          (extChartAt (𝓡 (m + 1)) x x)) a b)
    (j4 : ∀ κ, Module.End.HasEigenvalue
      (eHx g h hf x d7 N) κ → κ ≤ β)
    (u v : E (m + 1))
    (hu : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u u) = 1)
    (hv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) v v) = 1)
    (huv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u v) = 0) :
    let R := bxi g h hf x d7;
    -K - (bRO ((eHx g h hf x d7 N).trace ℝ
      (TangentSpace (𝓡 (m + 1)) x)) + ((m + 1 : ℕ) : ℝ) * β) * β ≤
      D.oH
        ((extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x) u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x) v) := by
  let R := bxi g h hf x d7
  have sy1 : ∀ κ, Module.End.HasEigenvalue
      (biu R.D R.D'
        (a6i (m := m + 1) (n := m + 2) f x)
        (extChartAt (𝓡 (m + 1)) x x) bnY) κ → κ ≤ β := by
    intro κ hκ
    apply j4
    have hκ' := syX
      g h hf x d7 N κ
    apply hκ'
    simpa [nOS] using hκ
  have hbound := syZ g h D hf x d7
    bnY fCx fCy K β hβ aEL sy1 u v hu hv huv
  have htrace := syY g h hf x d7 N
  rw [nOS] at hbound
  dsimp only at hbound htrace
  rw [← htrace] at hbound
  simpa [R] using hbound
end Poincare.Geometry.avP.aIX
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qi M] [Qp M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qi M] [Qp M] in
theorem sth
    (D : aO g) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : Qb (𝓡 n) x, -K ≤ D.oH x v w) :
    max 0 (D.aF x) ≤ D.aF x + (n : ℝ) ^ 2 * K := by
  have hb := D.g6o x K hsec
  apply max_le
  · nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hK]
  · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hK)
theorem ss6
    (D : aO g) {s : Set M} (hs : MeasurableSet s) {K : M → ℝ}
    (hK : ∀ x ∈ s, 0 ≤ K x)
    (hsec : ∀ x ∈ s, ∀ v w : Qb (𝓡 n) x,
      -K x ≤ D.oH x v w)
    (hR : IntegrableOn D.aF s g.e6)
    (hKi : IntegrableOn K s g.e6) :
    (∫ x in s, max 0 (D.aF x) ∂g.e6) ≤
      (∫ x in s, D.aF x ∂g.e6) +
        (n : ℝ) ^ 2 * ∫ x in s, K x ∂g.e6 := by
  have hP : IntegrableOn (fun x => max 0 (D.aF x)) s g.e6 := by
    simpa only [IntegrableOn, max_comm] using hR.pos_part
  have hb := setIntegral_mono_on hP (hR.add (hKi.const_mul ((n : ℝ) ^ 2))) hs
    (fun x hx => D.sth x (hK x hx) (hsec x hx))
  simpa only [Pi.add_apply, integral_add hR (hKi.const_mul ((n : ℝ) ^ 2)),
    integral_const_mul] using hb
end PoincareMT.aO
namespace PoincareMT
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem suT (D : aO g)
    (f : M → ℝ) (x : M) (hx : 0 < D.aiZ f x) :
    g.inner x (D.aGW f x) (D.aGW f x) = 1 := by
  simp only [aGW, map_smul, smul_apply, smul_eq_mul]
  change (Real.sqrt (D.aiZ f x))⁻¹ *
    ((Real.sqrt (D.aiZ f x))⁻¹ * D.aiZ f x) = 1
  have hs := Real.sq_sqrt hx.le
  have hn := (Real.sqrt_pos.mpr hx).ne'
  field_simp
  nlinarith
theorem suU (D : aO g)
    (f : M → ℝ) (x : M) :
    D.e4 x (D.aGW f x) (D.aGW f x) =
      D.e4 x (D.gradient f x) (D.gradient f x) / D.aiZ f x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hq : 0 ≤ D.aiZ f x := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  unfold aGW e4
  simp_rw [← D.bEt]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hq]
  exact (div_eq_inv_mul _ _).symm
theorem g6I (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qr (fun x => D.e4 x (D.aGW f x)
      (D.aGW f x)) {x | 0 < D.aiZ f x} := by
  have m5 : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => D.e4 x (D.gradient f x) (D.gradient f x)) := by
    intro x
    exact D.c7i.ceh
      (X := fun _ => D.gradient f) (fun _ => D.aH7 (hf x))
  have heq : (fun x => D.e4 x (D.aGW f x) (D.aGW f x)) =
      (fun x => D.e4 x (D.gradient f x) (D.gradient f x)) / D.aiZ f :=
    funext (D.suU f)
  rw [heq]
  exact m5.continuous.continuousOn.div
    (D.gkY hf).continuous.continuousOn (fun x hx => ne_of_gt hx)
theorem jeQ (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qr (D.cFX f) {x | 0 < D.aiZ f x} := by
  have h := (D.kG8 hf).add
    (D.g6I hf)
  have heq : D.cFX f = D.eHi f +
      (fun x => D.e4 x (D.aGW f x) (D.aGW f x)) := by
    funext x
    exact (sub_add_cancel _ _).symm
  rw [heq]
  exact h
end PoincareMT.aO
end
section
noncomputable section
open Set MeasureTheory TopologicalSpace Function
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qi M] [Qp M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem srL
    (g : RiemannianMetric n M) (p : M) (f : M → ℝ) :
    (∫ x, f x ∂(g.aFF p).e6) =
      ∫ x in connectedComponent p, f x ∂g.e6 := by
  let U := Poincare.atD (Qa ℝ (Fin n)) p
  have hi : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hmap := nMK isClosed_connectedComponent g
    (g.aFF p) (fun _ _ _ => rfl)
  have he := hi.integral_map (μ := (g.aFF p).e6) f
  rw [hmap] at he
  exact he.symm
theorem nML
    [Finite (ConnectedComponents M)]
    (g : RiemannianMetric n M) (f : M → ℝ) (hf : Integrable f g.e6) :
    letI := Fintype.ofFinite (ConnectedComponents M)
    (∫ x, f x ∂g.e6) =
      ∑ c : ConnectedComponents M,
        ∫ x, f x ∂(g.aFF (Quotient.out c)).e6 := by
  classical
  let := Fintype.ofFinite (ConnectedComponents M)
  have hmem (x:M) (c:ConnectedComponents M) :
      x∈connectedComponent (Quotient.out c) ↔ ConnectedComponents.mk x=c := by
    rw [←ConnectedComponents.coe_eq_coe']
    change ConnectedComponents.mk x=Quotient.mk'' (Quotient.out c) ↔ _
    rw [Quotient.out_eq']
  have hcover : (⋃ c:ConnectedComponents M, connectedComponent (Quotient.out c))=univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨ConnectedComponents.mk x,(hmem x _).mpr rfl⟩
  have hdisj : Pairwise (Disjoint on (fun c:ConnectedComponents M =>
      connectedComponent (Quotient.out c))) := by
    intro c d hcd
    apply disjoint_left.mpr
    intro x hx hx'
    exact hcd (((hmem x c).mp hx).symm.trans ((hmem x d).mp hx'))
  have he := integral_iUnion_fintype
    (fun c:ConnectedComponents M => (isClosed_connectedComponent (x := Quotient.out c)).measurableSet)
    hdisj (fun _ => hf.integrableOn)
  rw [hcover,setIntegral_univ] at he
  simpa only [srL] using he
theorem srM
    [CompactSpace M] (g : RiemannianMetric n M) (D : aO g) :
    letI : LocallyConnectedSpace M :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
    letI := Fintype.ofFinite (ConnectedComponents M)
    (∫ x, max 0 (D.aF x) ∂g.e6) =
      ∑ c : ConnectedComponents M,
        ∫ x, max 0 ((g.aFF (Quotient.out c)).abj.aF x)
          ∂(g.aFF (Quotient.out c)).e6 := by
  classical
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let := Fintype.ofFinite (ConnectedComponents M)
  have hf : Integrable (fun x => max 0 (D.aF x)) g.e6 :=
    (continuous_const.max D.ayr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [nML g _ hf]
  apply Finset.sum_congr rfl
  intro c _
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  symm
  exact (g.aFF (Quotient.out c)).abj.av9
    D isOpen_univ contMDiff_subtype_val.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
theorem nMM
    [CompactSpace M] (g : RiemannianMetric n M) (D : aO g)
    (E : M → ℝ) (hE : Integrable E g.e6)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C) (N : ℕ)
    (hcount : Nat.card (ConnectedComponents M)≤N)
    (hbound : ∀ p:M,
      (∫ x, max 0 ((g.aFF p).abj.aF x)
        ∂(g.aFF p).e6) ≤
      C*(A+∫ x, E x ∂(g.aFF p).e6)) :
    (∫ x, max 0 (D.aF x) ∂g.e6) ≤
      C*((N:ℝ)*A+∫ x, E x ∂g.e6) := by
  classical
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin n)) M
  let := Fintype.ofFinite (ConnectedComponents M)
  rw [srM g D]
  calc
    _ ≤ ∑ c:ConnectedComponents M,
        C*(A+∫ x, E x ∂(g.aFF (Quotient.out c)).e6) :=
      Finset.sum_le_sum (fun c _ => hbound (Quotient.out c))
    _ = C*((Nat.card (ConnectedComponents M):ℝ)*A+∫ x, E x ∂g.e6) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        ←nML g E hE]
    _ ≤ _ := by
      gcongr
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {E : Type*} [Qh E] [Qs ℝ E]
theorem uwN (g : RiemannianMetric n M) (p : M)
    (e : ℂ ≃L[ℝ] E) (a : E)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))}
    {f : E → M} {z : ℂ}
    (hf : Qz 𝓘(ℝ, E) (𝓡 n) f (a + e z))
    (hs : f (a + e z) ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (hg : gE.jd ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z))) =
      g.c7 (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z)))) (v w : ℂ) :
    gE.inner ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z)))
        (fderiv ℝ (fun y => (chartAt (Qa ℝ (Fin n)) p) (f (a + e y))) z v)
        (fderiv ℝ (fun y => (chartAt (Qa ℝ (Fin n)) p) (f (a + e y))) z w) =
      g.inner (f (a + e z)) (mfderiv 𝓘(ℝ, E) (𝓡 n) f (a + e z) (e v))
        (mfderiv 𝓘(ℝ, E) (𝓡 n) f (a + e z) (e w)) := by
  simpa +instances only [fderivWithin_univ, mfderivWithin_univ] using!
    oBl g p e a hf.mdifferentiableWithinAt
      (uniqueDiffWithinAt_univ (x := z))
      (show MapsTo (fun y => a + e y) univ univ from fun _ _ => mem_univ _) hs hg v w
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem oBa
    {g : RiemannianMetric n E} (D : aO g)
    {H : ℂ → E} {r : ℝ} (hr : 0 < r)
    {c : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hc : ContDiffOn ℝ ∞ c I)
    {sigma : ℝ → ℝ} (oO : ContDiff ℝ 1 sigma)
    (hs0 : sigma 0 ∈ I) (hc0 : deriv c (sigma 0) ≠ 0)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (fq : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → H (s : ℂ) = c (sigma s))
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T Complex.I) (T Complex.I) ∧
        g.inner (H z) (T 1) (T Complex.I) = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (hzero : fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      ContDiffOn ℝ 1 (amD H) (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      MemLp (fun z => fderiv ℝ (amD H) z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ (amD H) z Complex.I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖aEQ H r z - aEQ H r w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  obtain ⟨j, U, J, psi, V, hU, hJ, k2C, hsJ, hJI, -, -, hV, hinv, hVeq⟩ :=
    jrZ hI hs0 hc hc0
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have h0 : (0 : ℂ) ∈ K := by simp [K, hr.le]
  have hH0 : H 0 = c (sigma 0) := by simpa using fq 0 (by simp [hr.le])
  have hHU : ∀ᶠ z in 𝓝[K] (0 : ℂ), H z ∈ U :=
    (hH.continuousOn 0 h0).eventually (hU.mem_nhds (hH0.symm ▸ k2C))
  have uvs : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), sigma z.re ∈ J :=
    (oO.continuous.comp continuous_re).continuousAt.eventually
      (by simpa using hJ.mem_nhds hsJ)
  obtain ⟨e, he, b9E⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall K).mem_iff.mp
    (hHU.and (mem_nhdsWithin_of_mem_nhds uvs))
  let R := min r e / 2
  have hR : 0 < R := half_pos (lt_min hr he)
  have hRr : R < r := by dsimp only [R]; linarith [min_le_left r e]
  have hRe : R ≤ e := by dsimp only [R]; linarith [min_le_right r e]
  let KR := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  have hKR : KR ⊆ K := inter_subset_inter (closedBall_subset_closedBall hRr.le) Subset.rfl
  have cQ (z : ℂ) (hz : z ∈ KR) : H z ∈ U ∧ sigma z.re ∈ J :=
    b9E ⟨closedBall_subset_closedBall hRe hz.1, hKR hz⟩
  have hdiam (s : ℝ) (hs : ‖(s : ℂ)‖ ≤ R) : (s : ℂ) ∈ KR := by
    exact ⟨mem_closedBall_zero_iff.mpr hs, by simp⟩
  have laD (s : ℝ) (hs : ‖(s : ℂ)‖ ≤ R) : sigma s ∈ J := by
    simpa only [ofReal_re] using (cQ (s : ℂ) (hdiam s hs)).2
  have hb (s : ℝ) (hs : ‖(s : ℂ)‖ ≤ R) : H (s : ℂ) = c (sigma s) :=
    fq s (hs.trans hRr.le)
  have aak (s : ℝ) (hs : ‖(s : ℂ)‖ ≤ R) : V (H (s : ℂ)) = deriv c (sigma s) := by
    rw [(hVeq _ (cQ _ (hdiam s hs)).1).2.1, hb s hs, hinv _ (laD s hs)]
  have hder (z : ℂ) (hz : z ∈ KR) : fderivWithin ℝ H KR z = fderivWithin ℝ H K z :=
    fderivWithin_subset hKR ((bsY hR).2.2.1 z hz)
      ((hH z (hKR hz)).differentiableWithinAt one_ne_zero)
  have fKI (z : ℂ) (hz : z ∈ KR) :
      let T := fderivWithin ℝ H KR z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T Complex.I) (T Complex.I) ∧
        g.inner (H z) (T 1) (T Complex.I) = 0 := by
    dsimp only
    rw [hder z hz]
    exact abP z (hKR hz)
  have kZA : fderivWithin ℝ H KR 0 ≠ 0 := by
    rw [hder 0 (by simp [KR, hR.le])]
    exact hzero
  have hWR : (ball (0 : ℂ) R ∩ {z | 0 < z.im}) ⊆
      (ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    inter_subset_inter (ball_subset_ball hRr.le) Subset.rfl
  obtain ⟨d, hd, hdR, hqi, hq1, hqI, C, hC, aru⟩ :=
    uvt D hR oO
      (fun s hs => ((hc _ (hJI (laD s hs))).contDiffAt
        (hI.mem_nhds (hJI (laD s hs)))).differentiableAt (by simp))
      j hU hV (fun q hq => (hVeq q hq).2.2)
      (hH.mono hKR) (hHi.mono hWR) (fun z hz => (cQ z hz).1)
      hb aak fKI (fun z hz => heq z (hWR hz)) kZA
  refine ⟨d, hd, hdR.trans hRr, hqi, hq1, hqI, C, hC, ?_⟩
  intro z hz w hw
  have cHm : (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ⊆ KR :=
    inter_subset_inter (closedBall_subset_closedBall hdR.le) Subset.rfl
  have oR (p : ℂ) (hp : p ∈ KR) : aEQ H R p = aEQ H r p := by
    unfold aEQ
    rw [hder p hp]
  rw [← oR z (cHm hz), ← oR w (cHm hw)]
  exact aru z hz w hw
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem uda
    {F F' : ℝ → aW → ℝ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hF : ∀ s ∈ Ioo (-epsilon) epsilon, Qr (F s) pJ)
    (hF' : Qr (Function.uncurry F')
      (Ioo (-epsilon) epsilon ×ˢ pJ))
    (hdiff : ∀ s ∈ Ioo (-epsilon) epsilon, ∀ p ∈ pJ,
      Ja (fun r => F r p) (F' s p) s) :
    IntegrableOn (F' 0) pJ volume ∧
      Ja (fun s => ∫ p in pJ, F s p)
        (∫ p in pJ, F' 0 p) 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have cQ : Icc (-epsilon / 2) (epsilon / 2) ⊆ Ioo (-epsilon) epsilon := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod aR3).exists_bound_of_continuousOn
    (hF'.mono (prod_mono_left cQ))
  have hbound : Integrable (fun _ : aW => max C 0)
      (volume.restrict pJ) :=
    integrableOn_const aR3.measure_ne_top
  have bzV : IntegrableOn (F 0) pJ volume :=
    (hF 0 hzero).integrableOn_compact aR3
  have g9l : AEStronglyMeasurable (F' 0) (volume.restrict pJ) :=
    (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp => ⟨hzero, hp⟩)).aestronglyMeasurable cZR
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (-epsilon / 2) (epsilon / 2)) (bound := fun _ => max C 0)
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) _ bzV g9l _ hbound _
  · filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
    exact (hF s hs).aestronglyMeasurable cZR
  · filter_upwards [ae_restrict_mem cZR] with p hp s hs
    exact (hC (s, p) ⟨⟨hs.1.le, hs.2.le⟩, hp⟩).trans (le_max_left C 0)
  · filter_upwards [ae_restrict_mem cZR] with p hp s hs
    exact hdiff s (cQ ⟨hs.1.le, hs.2.le⟩) p hp
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open abq ah8 aRH
open Poincare.Geometry.avP.aIX
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {h : RiemannianMetric 2 (Qa ℝ (Fin 2))}
theorem uxK
    (D : aO g) (Dh : aO h)
    {f : EuclideanSpace ℝ (Fin 2) → M} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 n) ∞ f q)
    (d7 : ∀ᶠ q in 𝓝 p, ∀ a b, h.inner q a b =
      g.inner (f q) (mfderiv (𝓡 2) (𝓡 n) f q a) (mfderiv (𝓡 2) (𝓡 n) f q b))
    (u v : EuclideanSpace ℝ (Fin 2))
    (hu : h.inner p u u = 1) (hv : h.inner p v v = 1) (huv : h.inner p u v = 0)
    (ai3 :
      let c := extChartAt (𝓡 n) (f p)
      let F := c ∘ f
      let B := g.c7 c.symm
      aco (aaZ B) F (fun q => fderiv ℝ F q u) u p +
        aco (aaZ B) F (fun q => fderiv ℝ F q v) v p = 0) :
    Dh.aF p / 2 ≤
      D.oH (f p) (mfderiv (𝓡 2) (𝓡 n) f p u)
        (mfderiv (𝓡 2) (𝓡 n) f p v) := by
  let c := extChartAt (𝓡 n) (f p)
  let F := c ∘ f
  let B := g.c7 c.symm
  have hc (q : EuclideanSpace ℝ (Fin 2)) (hq : f q ∈ c.source) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (f q) :=
    contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hq)
  have lC : ∀ᶠ q in 𝓝 p, f q ∈ c.source :=
    hf.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (f p)).mem_nhds (mem_extChartAt_source (f p)))
  have hF : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q := by
    filter_upwards [hf, lC] with q hq hqc
    exact contMDiffAt_iff_contDiffAt.mp ((hc q hqc).comp q hq)
  have hdu (q : EuclideanSpace ℝ (Fin 2))
      (hq : ContMDiffAt (𝓡 2) (𝓡 n) ∞ f q) (hqc : f q ∈ c.source)
      (w : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ F q w = mfderiv (𝓡 n) (𝓡 n) c (f q) (mfderiv (𝓡 2) (𝓡 n) f q w) := by
    have hd := mfderiv_comp q ((hc q hqc).mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact congrArg (fun L => L w) hd
  obtain ⟨gE, DE, hgE⟩ := aO.fC0 g (f p)
  have hB : gE.jd =ᶠ[𝓝 (F p)] B := by
    filter_upwards [hgE] with y hy
    ext a b
    exact hy a b
  have hsource : ∀ᶠ q in 𝓝 p, ∀ a b, h.inner q a b =
      gE.inner (F q) (fderiv ℝ F q a) (fderiv ℝ F q b) := by
    filter_upwards [d7, hf, lC, hF.self_of_nhds.continuousAt.eventually hB]
      with q hq hqf hqc hqB a b
    change h.inner q a b = gE.jd (F q)
      (fderiv ℝ F q a) (fderiv ℝ F q b)
    rw [hqB, hdu q hqf hqc a, hdu q hqf hqc b]
    exact (hq a b).trans (c7J g (f p) hqc _ _).symm
  have ahj : DE.ajw (F p) = aaZ B (F p) := by
    ext a b
    rw [DE.glv, cem]
    simp only [ajp, hB.self_of_nhds, hB.fderiv_eq]
  have hcov (w : EuclideanSpace ℝ (Fin 2)) :
      a5a DE F p w w =
        aco (aaZ B) F (fun q => fderiv ℝ F q w) w p := by
    rw [← djL DE hF.self_of_nhds,
      awK, bp4, ahj]
  have hbound := uxC DE Dh hF hsource u v hu hv huv
    (by rw [hcov, hcov]; exact ai3)
  have hci : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm (F p) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (f p)
      (mem_extChartAt_target (f p))).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target (f p)))
  have hinv : ∀ᶠ y in 𝓝 (F p), (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target (f p))] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 n) (mem_extChartAt_source (f p))
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have yQ (w : EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓡 n) (𝓡 n) c.symm (F p) (fderiv ℝ F p w) =
        mfderiv (𝓡 2) (𝓡 n) f p w := by
    rw [hdu p hf.self_of_nhds lC.self_of_nhds w]
    exact congrArg (fun L => L (mfderiv (𝓡 2) (𝓡 n) f p w)) hid
  have hsec := DE.kHT D hci hinv hgE
    (fderiv ℝ F p u) (fderiv ℝ F p v)
  rw [yQ, yQ] at hsec
  have hpoint : c.symm (F p) = f p := c.left_inv (mem_extChartAt_source (f p))
  have hsec' : DE.oH (F p) (fderiv ℝ F p u) (fderiv ℝ F p v) =
      D.oH (f p) (mfderiv (𝓡 2) (𝓡 n) f p u)
        (mfderiv (𝓡 2) (𝓡 n) f p v) := by
    exact hsec.trans (congrArg (fun y => D.oH y
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 2) (𝓡 n) f p u)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 2) (𝓡 n) f p v)) hpoint)
  exact hbound.trans_eq hsec'
end PoincareMT
end
end
section
noncomputable section
open Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open Poincare.Geometry.avP.aIX
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uxG
    {g h : RiemannianMetric 2 (Qa ℝ (Fin 2))}
    (Dg : aO g) (Dh : aO h)
    {f : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    {p : Qa ℝ (Fin 2)} (hf : Qt ℝ ∞ f p)
    (d7 : ∀ᶠ q in 𝓝 p, ∀ u v : Qa ℝ (Fin 2), g.inner q u v =
      h.inner (f q) (fderiv ℝ f q u) (fderiv ℝ f q v)) :
    Dg.aF p / 2 = Dh.aF (f p) / 2 := by
  have hinv : ∀ᶠ q in 𝓝 p, (mfderiv (𝓡 2) (𝓡 2) f q).IsInvertible := by
    filter_upwards [d7] with q hq
    rw [mfderiv_eq_fderiv]
    have hi := g7f hq
    have hs := LinearMap.surjective_of_injective (f := (fderiv ℝ f q).toLinearMap) hi
    change (fderiv ℝ f q).IsInvertible
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f q)
      (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
  have aMg : ∀ᶠ q in 𝓝 p, ∀ u v : Qa ℝ (Fin 2), g.inner q u v =
      h.inner (f q) (mfderiv (𝓡 2) (𝓡 2) f q u) (mfderiv (𝓡 2) (𝓡 2) f q v) := by
    filter_upwards [d7] with q hq u v
    simp only [mfderiv_eq_fderiv]
    convert! hq u v using 1
  obtain ⟨L, hL⟩ := g.eJf p
  simp only [g.eJe] at hL
  let b (i : Fin 2) := L (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hb (i j : Fin 2) : g.inner p (b i) (b j) = if i = j then 1 else 0 := by
    rw [show g.inner p (b i) (b j) = _ from hL _ _]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j
  have hR := Dg.cqU Dh hf.contMDiffAt hinv aMg
    (b 0) (b 1) (b 0) (b 1)
  rw [Dg.cYp,
    Dh.cYp] at hR
  simp only [← aMg.self_of_nhds, hb] at hR
  norm_num at hR
  linarith only [hR]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
private theorem yAB {g : RiemannianMetric n M}
    (D : aO g) (x : M) :
    D.bEA (D.iQ x) x := by
  intro A _
  let I := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let R : I → I → I → I → ℝ :=
    fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : (I × I) × (I × I) => A z.1.1 z.1.2 * A z.2.1 z.2.2)
    (fun z : (I × I) × (I × I) => R z.1.1 z.1.2 z.2.1 z.2.2)
  have hCS : (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l) ^ 2 ≤
      (∑ i, ∑ j, A i j ^ 2) ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) := by
    simpa only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul, ← pow_two] using h
  have hA : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change |∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l| ≤
    Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) * ∑ i, ∑ j, A i j ^ 2
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hR]
  nlinarith [hCS]
variable [Qi M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
namespace oz
theorem p3J (K : oz n M)
    (t : ℝ) (ht : t ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, (K.flow.connection t).bEA C x := by
  obtain ⟨C, hC, hbound⟩ := K.a72 t ht
  refine ⟨C, hC, fun x A hA => ?_⟩
  exact (yAB (K.flow.connection t) x A hA).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound x))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
omit [Qi M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M] in
private theorem yAC {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v : Qb (𝓡 n) x) :
    D.e4 x (-v) (-v) = D.e4 x v v := by
  unfold aO.e4
  apply Finset.sum_congr rfl
  intro i _
  change (D.a3N x _ _) (-v) (-v) =
    (D.a3N x _ _) v v
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
theorem yAD (K : oz n M)
    (H : b6A.{u}) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ)
    (s : ℝ) (hs : s ∈ Ioo 0 τ) :
    -(K.flow.connection (0 - s)).aF (r.path.curve s) / s ≤
      c1z K.flow 0 r.path.curve r.bI3 s := by
  obtain ⟨dR, hdR, hineq⟩ := H.fkB n M K.flow K.complete
    K.au2 K.p3J K.a6N
    (0 - s) (by linarith [hs.1]) (r.path.curve s) (-jV r.path.curve s)
  have yAE := hdR.hasDerivAt (Iic_mem_nhds (by linarith [hs.1]))
  have wL : Ja
      (fun z => (K.flow.connection (0 - z)).aF (r.path.curve s))
      (-dR) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      yAE.comp s ((hasDerivAt_id s).const_sub 0)
  have abf := (r.ijX s hs).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  have hderiv : r.bI3 s = -dR := abf.unique wL
  simp only [yAC, map_neg] at hineq
  unfold c1z
  rw [hderiv]
  simp only [neg_neg, neg_div]
  linarith
theorem yAF (K : oz n M)
    (H : b6A.{u}) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    -ag4 K.flow 0 0 τ r.path.curve ≤
      bwq K.flow 0 r.path.curve r.bI3 τ := by
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 τ) :
      -aBX K.flow 0 r.path.curve s ≤
        s * Real.sqrt s * c1z K.flow 0 r.path.curve
          r.bI3 s := by
    have h := mul_le_mul_of_nonneg_left (K.yAD H r s hs)
      (mul_nonneg hs.1.le (Real.sqrt_nonneg s))
    have hcancel : s * Real.sqrt s *
        (-(K.flow.connection (0 - s)).aF (r.path.curve s) / s) =
        -Real.sqrt s * (K.flow.connection (0 - s)).aF (r.path.curve s) := by
      field_simp [hs.1.ne']
    rw [hcancel] at h
    have hinner : 0 ≤ (K.flow.metric (0 - s)).inner (r.path.curve s)
        (jV r.path.curve s) (jV r.path.curve s) := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨(K.flow.metric (0 - s)).toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := jV (n := n) r.path.curve s)
    unfold aBX
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) hinner]
  simpa only [ag4, bwq, Pi.neg_apply,
    intervalIntegral.integral_neg]
    using intervalIntegral.integral_mono_on_of_le_Ioo r.ai5.le
      r.path.a1G.neg r.jGx hpoint
theorem p30 (K : oz n M)
    (H : b6A.{u}) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    -2 * aat K.flow 0 p q τ / τ ≤
      bwq K.flow 0 r.path.curve r.bI3 τ /
        (τ * Real.sqrt τ) := by
  have yT : 0 < Real.sqrt τ := Real.sqrt_pos.mpr r.ai5
  have uj := (eq_div_iff (mul_pos (by norm_num : (0 : ℝ) < 2) yT).ne').mp
    r.ijW
  apply (le_div_iff₀ (mul_pos r.ai5 yT)).mpr
  calc
    (-2 * aat K.flow 0 p q τ / τ) * (τ * Real.sqrt τ) =
        -ag4 K.flow 0 0 τ r.path.curve := by
      rw [← uj]
      field_simp [r.ai5.ne']
    _ ≤ _ := K.yAF H r
theorem p31 (K : oz n M)
    (H : b6A.{u}) {R τ : ℝ} {p q : M}
    (Q : aKl K.flow 0 R)
    (r : aZQ K.flow 0 R p q τ) :
    aTL K.flow 0 r.representative τ q +
        (K.flow.connection (0 - τ)).aF q ≤
      3 * aat K.flow 0 p q τ / τ := by
  have h := K.p30 H r
  have oA := (Q.dFZ p q τ r).2.1
  rw [r.cbo (q, τ) r.aCc] at oA
  dsimp only at oA
  simp only [mul_div_assoc] at h ⊢
  linarith
theorem yAG (K : oz n M)
    (H : b6A.{u}) {R τ : ℝ} {p q : M}
    (Q : aKl K.flow 0 R)
    (r : aZQ K.flow 0 R p q τ) :
    (K.flow.connection (0 - τ)).aF q -
        2 * aat K.flow 0 p q τ / τ ≤
      deriv (fun s => r.representative (q, s)) τ := by
  have h := K.p30 H r
  have oA := (Q.dFZ p q τ r).1
  rw [r.cbo (q, τ) r.aCc] at oA
  have kF : bwq K.flow 0 r.path.curve r.bI3 τ /
      (2 * τ * Real.sqrt τ) =
      (bwq K.flow 0 r.path.curve r.bI3 τ /
        (τ * Real.sqrt τ)) / 2 := by ring
  rw [kF] at oA
  dsimp only at oA
  simp only [mul_div_assoc] at h ⊢
  linarith
end oz
namespace agf
theorem mcF {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    aTL K.flow 0 r.representative τ q +
        (K.flow.connection (0 - τ)).aF q ≤
      3 * aat K.flow 0 p q τ / τ := by
  obtain ⟨Q⟩ := P.bmG R (r.ai5.trans r.ad4)
  exact K.p31 P.cY1 Q r
theorem p3Q {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    -2 * aat K.flow 0 p q τ / τ ≤
      deriv (fun s => r.representative (q, s)) τ := by
  obtain ⟨Q⟩ := P.bmG R (r.ai5.trans r.ad4)
  obtain ⟨S⟩ := P.structural
  have hscalar := (S.structural M K).ahx (0 - τ) (by linarith [r.ai5]) q
  have h := K.yAG P.cY1 Q r
  simp only [mul_div_assoc] at h ⊢
  linarith
theorem cvt {K : oz n M}
    (P : agf K) (p : M) (τ : ℝ) (hτ : 0 < τ) :
    Qq (fun q => aat K.flow 0 p q τ) := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  exact D.continuous.comp_continuous (continuous_id.prodMk continuous_const)
    (fun q => ⟨mem_univ q, hτ, by linarith⟩)
theorem iCk {K : oz n M}
    (P : agf K) (p q : M) (τ : ℝ) (hτ : 0 < τ) :
    (K.flow.connection (0 - τ)).aF q ≤
      3 * aat K.flow 0 p q τ / τ := by
  obtain ⟨Q⟩ := P.bmG (τ + 1) (by linarith)
  obtain ⟨U, _, hU, _, l7⟩ := Q.mcL p τ hτ (by linarith)
  have hclosed : IsClosed {q : M | (K.flow.connection (0 - τ)).aF q ≤
      3 * aat K.flow 0 p q τ / τ} :=
    isClosed_le (K.flow.connection (0 - τ)).ayr
      ((continuous_const.mul (P.cvt p τ hτ)).div_const τ)
  have hsubset : U ⊆ {q : M | (K.flow.connection (0 - τ)).aF q ≤
      3 * aat K.flow 0 p q τ / τ} := by
    intro y hy
    obtain ⟨r⟩ := l7 y hy
    have hbound := K.p31 P.cY1 Q r
    have hnorm : 0 ≤ aTL K.flow 0 r.representative τ y :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (le_add_of_nonneg_left hnorm).trans hbound
  exact hclosed.closure_subset_iff.mpr hsubset (hU q)
theorem cTU {K : oz n M}
    (P : agf K) (p q : M) (τ : ℝ) (hτ : 0 < τ) :
    0 < aat K.flow 0 p q τ := by
  obtain ⟨S⟩ := P.structural
  have hscalar := (S.structural M K).ahx (0 - τ) (by linarith) q
  have hbound := P.iCk p q τ hτ
  have hpos : 0 < 3 * aat K.flow 0 p q τ :=
    (div_pos_iff.mp (hscalar.trans_le hbound)).resolve_right
      (fun h => (not_lt_of_ge hτ.le) h.2) |>.1
  linarith
theorem yAu {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    |deriv (fun s => r.representative (q, s)) τ| ≤
      2 * aat K.flow 0 p q τ / τ := by
  obtain ⟨Q⟩ := P.bmG R (r.ai5.trans r.ad4)
  have ht := (Q.dFZ p q τ r).1
  have hg := (Q.dFZ p q τ r).2.1
  rw [r.cbo (q, τ) r.aCc] at ht hg
  dsimp only at ht hg
  have kF : bwq K.flow 0 r.path.curve r.bI3 τ /
      (2 * τ * Real.sqrt τ) =
      (bwq K.flow 0 r.path.curve r.bI3 τ /
        (τ * Real.sqrt τ)) / 2 := by ring
  rw [kF] at ht
  have hnorm : 0 ≤ aTL K.flow 0 r.representative τ q :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscalar := P.iCk p q τ r.ai5
  have hpos := div_pos (P.cTU p q τ r.ai5) r.ai5
  have jG := P.p3Q r
  simp only [mul_div_assoc] at hscalar jG ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end agf
namespace afq
end afq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
universe u
namespace PoincareMT
def iB3 : ℝ := 2
def dFT : ℝ := 10 * (1 + Real.exp 4)
def eyz : ℝ := fpi / 8
theorem yyx : 0 < iB3 := by
  norm_num [iB3]
theorem p22 : 0 < dFT := by
  unfold dFT
  positivity
theorem yyy : 0 < eyz :=
  div_pos yyz (by norm_num)
def jZC (H : fNu.{u} 3) :
    bvJ.{u} 3 iB3
      dFT eyz :=
  Classical.choice (H _ _ _ yyx
    p22 yyy)
def iB2 (H : fNu.{u} 3) :
    p23 where
  ewx := (jZC H).kappa
  lPo := (jZC H).aqS
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
local instance : Qd n6 e8 :=
  prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
local instance : Qd (Qa ℝ (Fin 3)) e8 :=
  RiemannianMetric.aAN (n := 2) (M := aZ)
local instance : Qe (𝓡 3) ∞ e8 :=
  RiemannianMetric.aKB (n := 2) (M := aZ)
private def eyB (a : ℝ) : Jc 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const
private theorem p3a (a z v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (eyB a) z v = v := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + a) z v = v
  rw [mfderiv_eq_fderiv]
  simp
  rfl
private theorem yyK
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a : ℝ) (z : e8) (v w : aiK z) :
    let d := (Poincare.Geometry.Riemannian.akh.av0 L).prodCongr
      (eyB a)
    ada 0 (d z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d z w) =
      ada 0 z v w := by
  dsimp only
  let f := Poincare.Geometry.Riemannian.akh.av0 L
  have hd := mfderiv_prodMap (p := z)
    (f.contMDiff.mdifferentiable (by simp) z.1)
    ((eyB a).contMDiff.mdifferentiable (by simp) z.2)
  change _ = _ at hd
  change ada 0 (f z.1, eyB a z.2)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map f (eyB a)) z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map f (eyB a)) z w) = _
  rw [hd]
  change ada 0 (f z.1, eyB a z.2)
    (mfderiv (𝓡 2) (𝓡 2) f z.1 v.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (eyB a) z.2 v.2)
    (mfderiv (𝓡 2) (𝓡 2) f z.1 w.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (eyB a) z.2 w.2) = _
  rw [p3a, p3a]
  simp only [ada, sub_zero, mul_one]
  have hs := Poincare.Geometry.Riemannian.akh.fDf L z.1 v.1 w.1
  exact congrArg (fun t : ℝ => 2 * t + v.2 * w.2) hs
theorem yyL (p q : e8) :
    ∃ e : Jc (𝓡 3) (𝓡 3) e8 e8 ∞,
      e p = q ∧ ∀ z v w,
        aHr.inner (e z)
          (mfderiv (𝓡 3) (𝓡 3) e z v) (mfderiv (𝓡 3) (𝓡 3) e z w) =
          aHr.inner z v w := by
  let L := (ℝ ∙ ((p.1 : Qa ℝ (Fin 3)) - q.1))ᗮ.reflection
  have hLp : L p.1 = q.1 := Submodule.reflection_sub (by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.property.trans q.1.property.symm)
  let d := (Poincare.Geometry.Riemannian.akh.av0 L).prodCongr
    (eyB (q.2 - p.2))
  let c := aLm
  let e := (c.symm.trans d).trans c
  have hec (z : e8) : e (c z) = c (d z) := by simp [e]
  refine ⟨e, ?_, ?_⟩
  · change ((Poincare.Geometry.Riemannian.akh.av0 L) p.1,
      p.2 + (q.2 - p.2)) = q
    apply Prod.ext
    · exact Subtype.ext hLp
    · dsimp; ring
  · intro z v w
    obtain ⟨z, rfl⟩ := c.surjective z
    let A := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z
    have hA : Function.Surjective A := by
      have hi := mfderiv_comp (c z) (c.contMDiff.mdifferentiable (by simp) _)
        (c.symm.contMDiff.mdifferentiable (by simp) _)
      rw [show (c ∘ c.symm : e8 → e8) = id from
        funext c.apply_symm_apply, mfderiv_id] at hi
      intro u
      refine ⟨mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c.symm (c z) u, ?_⟩
      have hu := congrArg (fun f => f u) hi
      change u = mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (c.symm (c z))
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c.symm (c z) u) at hu
      erw [c.symm_apply_apply] at hu
      exact hu.symm
    obtain ⟨v, rfl⟩ := hA v
    obtain ⟨w, rfl⟩ := hA w
    have hd : ∀ u : aiK z,
        mfderiv (𝓡 3) (𝓡 3) e (c z) (A u) =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (d z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d z u) := by
      intro u
      have h := congrArg (fun f => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z u)
        (show e ∘ c = c ∘ d from funext hec)
      rw [mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
        (c.contMDiff.mdifferentiable (by simp) _),
        mfderiv_comp z (c.contMDiff.mdifferentiable (by simp) _)
        (d.contMDiff.mdifferentiable (by simp) _)] at h
      exact h
    change aHr.inner (e (c z))
      (mfderiv (𝓡 3) (𝓡 3) e (c z) (A v))
      (mfderiv (𝓡 3) (𝓡 3) e (c z) (A w)) = _
    erw [hd v, hd w]
    rw [hec]
    exact (d73 (d z) _ _).trans
      ((yyK L (q.2 - p.2) z v w).trans
        (d73 z v w).symm)
theorem yyJ (p q : e8) (r : ℝ) :
    aHr.e6 (aHr.ball p r) =
      aHr.e6 (aHr.ball q r) := by
  obtain ⟨e, he, hg⟩ := yyL p q
  simpa only [he] using RiemannianMetric.fEX
    aHr aHr e (fun z v w => (hg z v w).symm) p r
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem olP (D : aO g) (x : M) :
    (g.acp D.v9 x) ^ 2 = D.z6 x := by
  let b := g.orthonormalBasis x
  let k := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  unfold RiemannianMetric.acp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change (∑ a : Fin 2 → k, (D.e4 x (b (a 0)) (b (a 1))) ^ 2) =
    ∑ i : k, ∑ j : k, (D.e4 x (b i) (b j)) ^ 2
  simpa [Fintype.sum_prod_type] using
    (finTwoArrowEquiv k).sum_comp (fun p : k × k => (D.e4 x (b p.1) (b p.2)) ^ 2)
theorem olQ (D : aO g)
    (hD : D.adt) (x : M) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : D.z6 x ≤ C ^ 2) (v : Qb (𝓡 n) x) :
    |D.e4 x v v| ≤ C * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv : 0 ≤ g.inner x v v := real_inner_self_nonneg (x := v)
  have h := M04.dMZ g hD.2.1 x ![v, v]
  rw [olP] at h
  simp only [aO.v9, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC hv)).mp
  rw [sq_abs, mul_pow]
  simpa only [pow_two] using h.trans
    (mul_le_mul_of_nonneg_right hnorm (mul_nonneg hv hv))
theorem jZw (D : aO g)
    (hD : D.adt) (x : M) :
    ∃ B : LinearMap.BilinForm ℝ (Qb (𝓡 n) x),
      ∀ v w, B v w = D.e4 x v w := by
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  have m5 (v w : Qb (𝓡 n) x) : D.e4 x v w = A ![v, w] := hA ![v, w]
  have hu0 (v w z : Qb (𝓡 n) x) :
      Function.update ![v, w] 0 z = ![z, w] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu1 (v w z : Qb (𝓡 n) x) :
      Function.update ![v, w] 1 z = ![v, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have ha1 (v w z : Qb (𝓡 n) x) :
      D.e4 x (v + w) z = D.e4 x v z + D.e4 x w z := by
    simp only [m5]
    simpa only [hu0] using A.map_update_add ![v, z] 0 v w
  have ha2 (v w z : Qb (𝓡 n) x) :
      D.e4 x z (v + w) = D.e4 x z v + D.e4 x z w := by
    simp only [m5]
    simpa only [hu1] using A.map_update_add ![z, v] 1 v w
  have hs1 (c : ℝ) (v w : Qb (𝓡 n) x) :
      D.e4 x (c • v) w = c • D.e4 x v w := by
    simp only [m5]
    simpa only [hu0] using A.map_update_smul ![v, w] 0 c v
  have hs2 (c : ℝ) (v w : Qb (𝓡 n) x) :
      D.e4 x v (c • w) = c • D.e4 x v w := by
    simp only [m5]
    simpa only [hu1] using A.map_update_smul ![v, w] 1 c w
  exact ⟨{
    toFun := fun v => {
      toFun := D.e4 x v
      map_add' := fun w z => ha2 w z v
      map_smul' := fun c w => hs2 c v w }
    map_add' := by intro v w; ext z; exact ha1 v w z
    map_smul' := by intro c v; ext w; exact hs1 c v w }, fun _ _ => rfl⟩
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yxz
    (g : RiemannianMetric n M) (b : M) (f : aZ → M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (V : aW → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    {v : ℝ × aZ → M} {ε : ℝ} (hε : 0 < ε)
    (hv : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (Ioo (-ε) ε ×ˢ (univ : Set aZ)))
    (jU : ∀ s ∈ Ioo (-ε) ε, ∀ z : aW,
      f (aeJ z) ∈ (extChartAt (𝓡 n) b).source →
        v (s, aeJ z) ∈ (extChartAt (𝓡 n) b).source ∧
          extChartAt (𝓡 n) b (v (s, aeJ z)) =
            extChartAt (𝓡 n) b (f (aeJ z)) + s • V z)
    (z : aW) (hz : f (aeJ z) ∈ (extChartAt (𝓡 n) b).source) :
    let u := (extChartAt (𝓡 n) b) ∘ (f ∘ aeJ)
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    HasDerivAt (fun s => bBX g (fun p => v (s, p)) z)
      (∑ i : Fin 2, B (u z)
        (aco (aaZ B) u V (EuclideanSpace.basisFun (Fin 2) ℝ i) z)
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))) 0 := by
  let φ := f ∘ aeJ
  let c := extChartAt (𝓡 n) b
  let u := c ∘ φ
  let B := g.c7 c.symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let O := φ ⁻¹' c.source
  have hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ := hf.comp bds
  have hO : IsOpen O := (isOpen_extChartAt_source b).preimage hφ.continuous
  have hu : ContDiffAt ℝ ∞ u z := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source, φ, Function.comp_apply] using hz)).comp z (hφ z))
  have hB : DifferentiableAt ℝ B (u z) :=
    ((g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (c.map_source hz))).differentiableAt (by simp)
  have hterm (i : Fin 2) := q6.nU8 (u := u) (V := V)
    z (e i) hB (cYl g b (c.map_source hz))
    (fun _ _ => g.symm _ _ _) (c7E g b (u z))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)]
    with s hs
  have juv : ContMDiff (𝓡 2) (𝓡 n) ∞ (fun y => v (s, aeJ y)) := by
    intro y
    have hva : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
        (s, aeJ y) := hv.contMDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ (aeJ y)⟩)
    exact hva.comp y (contMDiffAt_const.prodMk (bds y))
  have heq : (fun y => c (v (s, aeJ y))) =ᶠ[𝓝 z]
      (fun y => u y + s • V y) := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact (jU s hs y hy).2
  have hd : HasFDerivAt (fun y => u y + s • V y)
      (fderiv ℝ u z + s • fderiv ℝ V z) z :=
    (hu.differentiableAt (by simp)).hasFDerivAt.add
      ((hV.differentiable (by simp) z).hasFDerivAt.const_smul s)
  change agl g (fun y => v (s, aeJ y)) z = _
  rw [enP g b
    (juv.mdifferentiable (by simp) z) (jU s hs z hz).1]
  dsimp only [Function.comp_def]
  rw [heq.fderiv_eq, hd.fderiv, (jU s hs z hz).2, Finset.mul_sum]
  rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open Poincare.Geometry.avP.Operator
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yxK (D : aO g)
    (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      D.e4 x (b 0) (b 0) + D.e4 x (b 1) (b 1) =
        D.aF x / 2 + D.jW x (b 0) (b 1) (b 0) (b 1) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  have hzero (i : Fin 3) : D.jW x (b i) (b i) (b i) (b i) = 0 := by
    have h := M04.awa D x (b i) (b i) (b i) (b i)
    linarith
  have hswap (i j : Fin 3) : D.jW x (b i) (b j) (b i) (b j) =
      D.jW x (b j) (b i) (b j) (b i) := by
    rw [M04.awa, M04.ayW, neg_neg]
  have h0 := D.gKQ hD x b (b 0) (b 0)
  have h1 := D.gKQ hD x b (b 1) (b 1)
  have hs := D.fW2 hD x b
  rw [gll] at hs
  have hs' : D.aF x = 2 *
      (D.jW x (b 1) (b 2) (b 1) (b 2) +
        D.jW x (b 2) (b 0) (b 2) (b 0) +
        D.jW x (b 0) (b 1) (b 0) (b 1)) := by
    simpa [Matrix.trace, Matrix.diag, bxm, Fin.sum_univ_succ,
      aFG, aFH, add_assoc] using hs
  simp only [Fin.sum_univ_three, hzero, zero_add, add_zero] at h0 h1
  rw [hswap 1 0] at h1
  rw [hswap 2 0] at hs'
  linarith
theorem yxD (D : aO g)
    (hD : D.adt) (x : M) (u v : Qb (𝓡 3) x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (huv : g.inner x u v = 0) :
    D.e4 x u u + D.e4 x v v =
      D.aF x / 2 + D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  obtain ⟨b, hb0, hb1⟩ := q6.sOD
    (E := Qb (𝓡 3) x)
    (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp)
    u v hu hv huv
  simpa only [hb0, hb1] using yxK D hD x b
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem p2V (g : RiemannianMetric n M)
    {v : ℝ × aZ → M} {ε : ℝ}
    (hv : Qn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (Ioo (-ε) ε ×ˢ (univ : Set aZ))) :
    Qk ℝ ∞ (fun q : ℝ × aW =>
      bBX g (fun p => v (q.1, p)) q.2)
      (Ioo (-ε) ε ×ˢ (univ : Set aW)) := by
  have hfst : Qg 𝓘(ℝ, ℝ × aW) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × aW → ℝ) := contDiff_fst.contMDiff
  have hsnd : Qg 𝓘(ℝ, ℝ × aW) (𝓡 2) ∞
      (Prod.snd : ℝ × aW → aW) := contDiff_snd.contMDiff
  have u7 := hfst.prodMk (bds.comp hsnd)
  intro q hq
  have hvq : Ql ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (q.1, aeJ q.2) := hv.contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ (aeJ q.2)⟩)
  exact (yxJ g (hvq.comp q (u7 q))).contDiffWithinAt
theorem yxU (g : RiemannianMetric n M)
    {v : ℝ × aZ → M} {ε : ℝ} (hε : 0 < ε)
    (hv : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (Ioo (-ε) ε ×ˢ (univ : Set aZ)))
    {K : Set aW} (hK : IsCompact K)
    (hfix : ∀ s ∈ Ioo (-ε) ε, ∀ z ∉ K,
      v (s, aeJ z) = v (0, aeJ z)) :
    let E := fun q : ℝ × aW => bBX g (fun p => v (q.1, p)) q.2
    Integrable (fun z => fderiv ℝ E (0, z) (1, 0)) volume ∧
      HasDerivAt (fun s => aOV g (fun p => v (s, p)))
        (∫ z : aW, fderiv ℝ E (0, z) (1, 0)) 0 := by
  let E := fun q : ℝ × aW => bBX g (fun p => v (q.1, p)) q.2
  let G := fun s z => fderiv ℝ E (s, z) (1, 0)
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hO : IsOpen (Ioo (-ε) ε ×ˢ (univ : Set aW)) := isOpen_Ioo.prod isOpen_univ
  have hE : ContDiffOn ℝ ∞ E (Ioo (-ε) ε ×ˢ (univ : Set aW)) :=
    p2V g hv
  have hEs (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : Continuous (fun z => E (s, z)) :=
    hE.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hs, mem_univ z⟩)
  have hG : ContinuousOn (Function.uncurry G) (Ioo (-ε) ε ×ˢ (univ : Set aW)) :=
    ((hE.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdiff (s : ℝ) (hs : s ∈ Ioo (-ε) ε) (z : aW) :
      HasDerivAt (fun t => E (t, z) - E (0, z)) (G s z) s := by
    have hEp : ContDiffAt ℝ ∞ E (s, z) := hE.contDiffAt (hO.mem_nhds ⟨hs, mem_univ z⟩)
    have hd := hEp.differentiableAt (by simp)
    have ht : HasDerivAt (fun t : ℝ => (t, z)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact (hd.hasFDerivAt.comp_hasDerivAt (l := E) (f := fun t : ℝ => (t, z)) s ht).sub_const _
  have hsupp (s : ℝ) (hs : s ∈ Ioo (-ε) ε) (z : aW) (hz : z ∉ K) :
      E (s, z) - E (0, z) = 0 := by
    apply sub_eq_zero.mpr
    apply fEp g
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact hfix s hs y hy
  obtain ⟨bOM, hd⟩ := q6.kMi
    (μ := volume) (F := fun s z => E (s, z) - E (0, z)) (F' := G) hK hε
    (fun s hs => (hEs s hs).sub (hEs 0 hzero)) hG hdiff hsupp
  refine ⟨bOM, ?_⟩
  have yxW (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      ContMDiff (𝓡 2) (𝓡 n) ∞ (fun p => v (s, p)) := by
    have hi : ContMDiff (𝓡 2) ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞
        (fun p : aZ => (s, p)) := contMDiff_const.prodMk contMDiff_id
    intro p
    have hvp : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v (s, p) := hv.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ p⟩)
    exact hvp.comp p (hi p)
  have hEi (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : Integrable (fun z => E (s, z)) volume := by
    change Integrable (bBX g (fun p : aZ => v (s, p))) volume
    exact eIi g (fun p : aZ => v (s, p))
      ((yxW s hs).of_le (by simp))
  apply (hd.add_const (aOV g (fun p => v (0, p)))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
  dsimp only [aOV]
  rw [integral_sub (hEi s hs) (hEi 0 hzero)]
  change (∫ z : aW, E (s, z)) = (∫ z : aW, E (s, z)) -
    (∫ z : aW, E (0, z)) + ∫ z : aW, E (0, z)
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
noncomputable def dF6 (C : l5.{u}) (p : C.carrier) :
    d5.{u} 3 where
  carrier := Poincare.atD (Qa ℝ (Fin 3)) p
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
  connected := isConnected_univ
noncomputable def dF7 (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) : (dF6 C p).metric :=
  g.aFF p
theorem gLt (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (x : (dF6 C p).carrier)
    (v w : Qb (𝓡 3) x) :
    (dF7 C p g).inner x v w = g.inner x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : (dF6 C p).carrier → C.carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : (dF6 C p).carrier → C.carrier) x w) :=
  rfl
theorem yMn (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (x y : (dF6 C p).carrier) :
    (dF7 C p g).edist x y = g.edist x.val y.val :=
  g.dw7 isClosed_connectedComponent (dF7 C p g)
    (gLt C p g) x y
theorem yMo (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (x : (dF6 C p).carrier) (r : ℝ) :
    Subtype.val '' (dF7 C p g).ball x r = g.ball x.val r :=
  g.jje isClosed_connectedComponent (dF7 C p g)
    (gLt C p g) x r
theorem yMp (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (x : (dF6 C p).carrier) (r : ℝ) :
    (dF7 C p g).e6 ((dF7 C p g).ball x r) =
      g.e6 (g.ball x.val r) :=
  g.kHo isClosed_connectedComponent (dF7 C p g)
    (gLt C p g) x r
theorem yMq
    (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (x : (dF6 C p).carrier) (r : ℝ)
    (hcompact : Qm (closure (g.ball x.val r))) :
    Qm (closure ((dF7 C p g).ball x r)) := by
  have hclosed : IsClosed (Poincare.atD
      (Qa ℝ (Fin 3)) p : Set C.carrier) := isClosed_connectedComponent
  have hpre := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact
  apply hpre.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro y hy
  apply subset_closure
  change g.edist x.val y.val < ENNReal.ofReal r
  exact (yMn C p g x y).symm.trans_lt hy
theorem yMr
    (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (D : aO g)
    (m : ℕ) (x : (dF6 C p).carrier) :
    (dF7 C p g).abj.aah m x =
      D.aah m x.val := by
  have hlocal : Qw (𝓡 3) (𝓡 3) ∞
      (Subtype.val : (dF6 C p).carrier → C.carrier) :=
    Poincare.auM (𝓡 3) _
  exact (dF7 C p g).abj.ckG D
    isOpen_univ hlocal.contMDiff.contMDiffOn
    (fun y _ => ⟨hlocal.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun y _ v w => gLt C p g y v w) m (mem_univ x)
end PoincareMT.M30
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qh E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem wf1
    {A B : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, Qt ℝ ∞ f y)
    (hA : ∀ᶠ y in 𝓝 x, Qt ℝ ∞ A y)
    (hB : ∀ᶠ y in 𝓝 (f x), Qt ℝ ∞ B y)
    (hAi : (A x).IsInvertible) (hBi : (B (f x)).IsInvertible)
    (a8J : ∀ᶠ y in 𝓝 (f x), ∀ u v, B y u v = B y v u)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      A y u v = B (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ (fderiv ℝ f) y =
      eop
        (abq.aaZ A y,
          (abq.aaZ B (f y), fderiv ℝ f y)) := by
  have hfc := hf.self_of_nhds.continuousAt
  have hopen : IsOpen {Q : E →L[ℝ] E →L[ℝ] ℝ | Q.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  have jLb : ∀ᶠ y in 𝓝 x, (A y).IsInvertible :=
    hA.self_of_nhds.continuousAt.eventually (hopen.mem_nhds hAi)
  have fGU : ∀ᶠ y in 𝓝 (f x), (B y).IsInvertible :=
    hB.self_of_nhds.continuousAt.eventually (hopen.mem_nhds hBi)
  filter_upwards [hf, hA, hfc.eventually hB, jLb, hfc.eventually fGU,
    hfc.eventually a8J, d7.eventually_nhds] with y hfy hAy hBy peP wf2 hsymm hm
  exact kOH
    (hAy.differentiableAt (by simp)) (hBy.differentiableAt (by simp))
    peP wf2 hsymm hfy
    (faU peP hm.self_of_nhds) hm
theorem wf0
    {ι : Type*} {A B : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    {f : ι → E → E} (x : ι → E)
    (hf : ∀ i, ∀ᶠ y in 𝓝 (x i), Qt ℝ ∞ (f i) y)
    (hA : ∀ i, ∀ᶠ y in 𝓝 (x i), Qt ℝ ∞ (A i) y)
    (hB : ∀ i, ∀ᶠ y in 𝓝 (f i (x i)), Qt ℝ ∞ (B i) y)
    (r : ℕ) (hr : 1 ≤ r)
    (hAj : ∃ C : ℝ, ∀ i j, j ≤ r → ‖iteratedFDeriv ℝ j (A i) (x i)‖ ≤ C)
    (hBj : ∃ C : ℝ, ∀ i j, j ≤ r → ‖iteratedFDeriv ℝ j (B i) (f i (x i))‖ ≤ C)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bK8 : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (x i) v v)
    (bp7 : ∀ i v, b * ‖v‖ ^ 2 ≤ B i (f i (x i)) v v)
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (x i)‖ ≤ C)
    (a8J : ∀ i, ∀ᶠ y in 𝓝 (f i (x i)), ∀ u v, B i y u v = B i y v u)
    (d7 : ∀ i, ∀ᶠ y in 𝓝 (x i), ∀ u v,
      A i y u v = B i (f i y) (fderiv ℝ (f i) y u) (fderiv ℝ (f i) y v)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j, j ≤ r + 1 →
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C := by
  have hf₀ (i : ι) : Qt ℝ ∞ (f i) (x i) := (hf i).self_of_nhds
  have hA₀ (i : ι) : Qt ℝ ∞ (A i) (x i) := (hA i).self_of_nhds
  have hB₀ (i : ι) : Qt ℝ ∞ (B i) (f i (x i)) := (hB i).self_of_nhds
  have hAi (i : ι) : (A i (x i)).IsInvertible :=
    bu6 ha (bK8 i)
  have hBi (i : ι) : (B i (f i (x i))).IsInvertible :=
    bu6 hb (bp7 i)
  obtain ⟨CA, hCA⟩ := hAj
  obtain ⟨CB, hCB⟩ := hBj
  have fO : ∃ C : ℝ, ∀ i, ‖fderiv ℝ (f i) (x i)‖ ≤ C := by
    refine ⟨Real.sqrt (max CA 0 / b), fun i => ?_⟩
    apply gn5 (A i (x i)) (B i (f i (x i)))
      (fderiv ℝ (f i) (x i)) hb (le_max_right _ _)
      (fun v => ?_) (bp7 i) (fun u v => ((d7 i).self_of_nhds u v).symm)
    have hnorm : ‖A i (x i)‖ ≤ max CA 0 :=
      (by simpa only [norm_iteratedFDeriv_zero] using hCA i 0 (Nat.zero_le r) :
        ‖A i (x i)‖ ≤ CA).trans (le_max_left _ _)
    calc
      A i (x i) v v ≤ ‖A i (x i) v v‖ := le_abs_self _
      _ ≤ ‖A i (x i)‖ * (‖v‖ * ‖v‖) := by
        simpa only [mul_assoc] using (A i (x i)).le_opNorm₂ v v
      _ ≤ max CA 0 * (‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = max CA 0 * ‖v‖ ^ 2 := by rw [pow_two]
  obtain ⟨CΓA, _, hΓA⟩ := peQ x hA₀ (r - 1)
    ⟨CA, fun i j hj => hCA i j (by omega)⟩ ha bK8
  obtain ⟨CΓB, _, hΓB⟩ := peQ (fun i => f i (x i))
    hB₀ (r - 1) ⟨CB, fun i j hj => hCB i j (by omega)⟩ hb bp7
  obtain ⟨C, hC, hCj⟩ := wfK x hf₀
    (fun i => abq.aOg (hA₀ i) (hAi i))
    (fun i => abq.aOg (hB₀ i) (hBi i))
    (r - 1) ⟨CΓA, hΓA⟩ ⟨CΓB, hΓB⟩ hzero fO
    (fun i => wf1 (hf i) (hA i) (hB i)
      (hAi i) (hBi i) (a8J i) (d7 i))
  exact ⟨C, hC, fun i j hj => hCj i j (by omega)⟩
end PoincareMT.aF4
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qv M]
theorem lFf (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) (p : M) :
    ∃! r : ℝ, 0 < r ∧ aem g D (g.ball p r) = r⁻¹ ^ 2 := by
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  have hclosure (x : M) (r : ℝ) (hr : 0 < r) :
      closure (Metric.ball x r) = Metric.closedBall x r :=
    dph.jK6
      (fun x y _ _ hr hε ↦ g.hN5 x y hr hε) x hr
  have hsup (r : ℝ) : aem g D (g.ball p r) =
      sSup (D.aF '' Metric.ball p r) := by
    rw [g.toMetricSpace_ball]
    unfold aem
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨r, hr, huniq⟩ := dph.pex
    hclosure D.aF D.ayr hscalar p
  refine ⟨r, ⟨hr.1, (hsup r).trans hr.2⟩, ?_⟩
  intro s hs
  exact huniq s ⟨hs.1, (hsup s).symm.trans hs.2⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
theorem o92
    (K : oz 3 M) {t epsilon : ℝ} (ht : t ≤ 0)
    (hε : 0 < epsilon) (aHu : epsilon < 1 / 2)
    (x : M) (hR : 0 < (K.flow.connection t).aF x)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (q : aZ) (hq : Φ (q, 0) = x)
    (oq : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (fun z v w => (K.flow.connection t).aF x *
        oP
          (K.flow.metric (t + u / (K.flow.connection t).aF x))
          Φ z v w) = ada u) :
    ∃ N : amh K t epsilon,
      N.center = x ∧ N.adU.cO = Φ := by
  let R := (K.flow.connection t).aF x
  let e := Φ.toHomeomorph.toOpenPartialHomeomorph.restrOpen
    (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) (isOpen_univ.prod isOpen_Ioo)
  have hsource : e.source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    change univ ∩ (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) = _
    exact univ_inter _
  have agO : e '' (univ ×ˢ ({0} : Set ℝ)) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ from
        ⟨neg_neg_of_pos hpos, hpos⟩)⟩
  have jg : (R ^ (-1 / 2 : ℝ))⁻¹ ^ (2 : ℕ) = R := by
    rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num [R]
  have yP : (fun z v w => R *
      oP (K.flow.metric t) Φ z v w) =
        ada 0 := by
    simpa only [zero_div, add_zero] using oq 0 (by norm_num)
  let terminal : d9 (K.flow.metric t) := {
    epsilon := epsilon
    epsilon_pos := hε
    aiJ := aHu
    scale := R ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := x
    connection := K.flow.connection t
    aiy := hR
    aye := rfl
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := e
    cO_eq := fun _ => rfl
    acz := Φ.contMDiff.contMDiffOn
    dD := e.symm
    aa3 := fun _ hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := Φ.symm.contMDiff.contMDiffOn
    lK := e '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay :=
      ⟨(q, 0), ⟨mem_univ _, mem_singleton _⟩, hq⟩
    abQ := agO
    aj0 := ⟨by
      change acF epsilon 0 (fun z v w =>
        (R ^ (-1 / 2 : ℝ))⁻¹ ^ (2 : ℕ) *
          oP (K.flow.metric t) Φ z v w)
      rw [jg, yP]
      exact o9Z hε 0⟩ }
  refine ⟨{
    agF := ht
    center := x
    duration := R⁻¹
    cRJ := inv_pos.mpr hR
    d92 := inv_mul_cancel₀ hR.ne'
    adU := terminal
    bhz := rfl
    aZU := rfl
    bPO := rfl
    aj0 := ?_ }, rfl, rfl⟩
  change aiP epsilon (Ioc (-1 : ℝ) 0)
    (fun u z v w => (K.flow.connection t).aF x *
      oP
        (K.flow.metric (t + u / (K.flow.connection t).aF x)) Φ z v w)
  refine ⟨?_, 0, sq_pos_of_pos hε, ?_⟩
  · intro u hu
    dsimp only
    rw [oq u hu]
    exact (o9Y hε (Ioc (-1 : ℝ) 0)).1 u hu
  · intro u hu z _
    dsimp only
    rw [oq u hu, jJR]
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
private theorem pgm
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (q : aZ) (f : e8 → M)
    (p : n6)
    (hf : Qz ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2))
    (v : n6) :
    mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (fun y => f ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)) p v =
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1 v.1, v.2) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hc : Qz (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let L₁ := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
  let L₂ := ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ
  have h₁ := hc.comp p L₁.mdifferentiableAt
  have h₂ := L₂.mdifferentiableAt (x := p)
  have hh := mfderiv_comp p hf (h₁.prodMk h₂)
  have hL₁ : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = L₁ :=
    L₁.mfderiv_eq
  have hL₂ : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) L₂ p = L₂ :=
    L₂.mfderiv_eq
  rw [mfderiv_prodMk h₁ h₂, mfderiv_comp p hc L₁.mdifferentiableAt, hL₁, hL₂] at hh
  exact congrArg (fun L => L v) hh
noncomputable def bFQ (p : n6) :
    n6 →L[ℝ] n6 →L[ℝ] ℝ :=
by
  let B : n6 →L[ℝ] n6 →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (σ₁₃' := RingHom.id ℝ)
      (innerSL ℝ : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) →L[ℝ] ℝ)
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  exact (2 * (16 / (‖p.1‖ ^ 2 + 4) ^ 2)) • B +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ)
      (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ)
@[simp] theorem ctI
    (p v w : n6) :
    bFQ p v w =
      2 * (16 / (‖p.1‖ ^ 2 + 4) ^ 2) * ⟪v.1, w.1⟫_ℝ + v.2 * w.2 := rfl
theorem jB9
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {Φ : e8 → M}
    (hΦ : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    (s : ℝ)
    (aeV : (fun z v w => s * oP g Φ z v w) =
      ada 0) (q : aZ) (p : n6) :
    s • g.aiY
      (fun x => Φ ((chartAt (Qa ℝ (Fin 2)) q).symm x.1, x.2)) p =
      bFQ p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let c := chartAt (Qa ℝ (Fin 2)) q
  have h := congrArg (fun B : abl =>
    B (c.symm p.1, p.2)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1, v.2)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 w.1, w.2)) aeV
  change s * g.inner (Φ (c.symm p.1, p.2))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (c.symm p.1, p.2)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1, v.2))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (c.symm p.1, p.2)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 w.1, w.2)) =
    2 * (1 - 0) * (ady 2).inner (c.symm p.1)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1)
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 w.1) + v.2 * w.2 at h
  rw [cOo] at h
  simp only [smul_apply, smul_eq_mul,
    RiemannianMetric.cGz, ctI]
  rw [pgm q Φ p ((hΦ _).mdifferentiableAt (by simp)),
    pgm q Φ p ((hΦ _).mdifferentiableAt (by simp))]
  convert h using 1
  ring
theorem fOg :
    Qy ℝ ∞ bFQ := by
  let : IsBoundedSMul ℝ
      (n6 →L[ℝ] n6 →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := n6 →L[ℝ] n6 →L[ℝ] ℝ)
  have hs : Qy ℝ ∞ (fun p : n6 =>
      2 * (16 / (‖p.1‖ ^ 2 + 4) ^ 2)) :=
    contDiff_const.mul (contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 2)
      (fun p => by positivity))
  exact (hs.smul contDiff_const).add contDiff_const
theorem pgj
    {K : Set n6} (hK : Qm K) (m : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m bFQ x‖ ≤ Z := by
  have hcont := ContDiff.continuous_iteratedFDeriv (m := m)
    (by norm_cast; exact le_top : (m : ℕ∞ω) ≤ ∞) fOg
  obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max 0 Z, le_max_left _ _, fun x hx => (hZ x hx).trans (le_max_right _ _)⟩
theorem jLB
    (r : ℝ) (v : n6) :
    ‖v‖ ^ 2 ≤ bFQ (0, r) v v ∧
      bFQ (0, r) v v ≤ 3 * ‖v‖ ^ 2 := by
  simp only [ctI, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    real_inner_self_eq_norm_sq]
  norm_num
  constructor
  · rw [Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖v.1‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg v.2, sq_nonneg ‖v.1‖]
  · have h₁ := norm_fst_le v
    have h₂ := norm_snd_le v
    have h₂sq : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      have := sq_le_sq₀ (norm_nonneg v.2) (norm_nonneg v) |>.mpr h₂
      simpa only [Real.norm_eq_abs, sq_abs] using this
    nlinarith [sq_le_sq₀ (norm_nonneg v.1) (norm_nonneg v) |>.mpr h₁]
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
theorem bS4
    (u : ℝ) (q : aZ) (p : n6) (a b : Fin 3) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b =
      2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2) *
        ⟪(oK a).1, (oK b).1⟫_ℝ +
        (oK a).2 * (oK b).2 := by
  change 2 * (1 - u) * (ady 2).inner
    ((chartAt (Qa ℝ (Fin 2)) q).symm p.1)
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1
      (oK a).1)
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1
      (oK b).1) + _ = _
  rw [cOo]
  ring
theorem lDg
    (u : ℝ) (p q : aZ) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) p) := by
  funext x a b
  rw [bS4, bS4]
theorem fgO
    (u : ℝ) (p q : aZ) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) =
      akc u (chartAt (Qa ℝ (Fin 2)) p) := by
  funext x a b d
  simp only [akc, lDg u p q]
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pgd
    (q : aZ) (p : n6) :
    (mfderiv 𝓘(ℝ, n6) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun y : n6 =>
        ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)) p).IsInvertible := by
  have hp : p ∈ (extChartAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (q, (0 : ℝ))).target := by
    simp [bfL]
  have h := isInvertible_mfderivWithin_extChartAt_symm hp
  have hrange : range ((𝓡 2).prod 𝓘(ℝ, ℝ)) = univ := by
    change range (id : n6 → n6) = univ
    exact range_id
  rw [hrange, mfderivWithin_univ] at h
  convert! h using 1
namespace adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem pge
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    {K : Set n6} (hK : Qm K) :
    ∀ᶠ i in atTop, ∀ q : aZ,
      ∃ U : Set n6, IsOpen U ∧ K ⊆ U ∧
        Qn 𝓘(ℝ, n6) (𝓡 3) ∞
          (fun y => ((G.embedding i).toFun
            (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2) U ∧
        ∀ y ∈ U, (mfderiv 𝓘(ℝ, n6) (𝓡 3)
          (fun z => ((G.embedding i).toFun
            (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm z.1, z.2))).2) y).IsInvertible := by
  have hcompact : Qm (univ ×ˢ (Prod.snd '' K) : Set e8) :=
    isCompact_univ.prod (hK.image continuous_snd)
  obtain ⟨j, hj⟩ := G.aoZ (hcompact.image Φ.continuous)
  filter_upwards [eventually_ge_atTop j] with i hji q
  let c : n6 → e8 :=
    fun y => ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
  let f : n6 → G.f9.carrier := Φ ∘ c
  let e : G.f9.carrier → (S.carrier (G.subsequence i)).carrier :=
    fun x => ((G.embedding i).toFun (0, x)).2
  let U := f ⁻¹' G.exhaustion j
  have hf : Qg 𝓘(ℝ, n6) (𝓡 3) ∞ f :=
    Φ.contMDiff.comp (byl q)
  have hU : IsOpen U := (G.ae9 j).preimage hf.continuous
  have hKU : K ⊆ U := by
    intro y hy
    exact hj (mem_image_of_mem Φ ⟨mem_univ _, mem_image_of_mem Prod.snd hy⟩)
  have hmem (y : n6) (hy : y ∈ U) : f y ∈ G.exhaustion i :=
    G.auQ hji hy
  have he (y : n6) (hy : y ∈ U) :
      Ql (𝓡 3) (𝓡 3) ∞ e (f y) :=
    (G.embedding i).aVQ (G.ae9 i) hzero (hmem y hy)
  refine ⟨U, hU, hKU, ?_, ?_⟩
  · intro y hy
    exact ((he y hy).comp y (hf y)).contMDiffWithinAt
  · intro y hy
    have hi : (mfderiv (𝓡 3) (𝓡 3) e (f y)).IsInvertible := by
      have hb := (G.embedding i).dcy
        (G.ae9 i) hzero (hmem y hy)
      let L : Qa ℝ (Fin 3) ≃L[ℝ] Qa ℝ (Fin 3) :=
        ContinuousLinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) e (f y))
          (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
      exact ⟨L, rfl⟩
    have hΦi : (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (c y)).IsInvertible :=
      ⟨Φ.mfderivToContinuousLinearEquiv (by simp) (c y), rfl⟩
    change (mfderiv 𝓘(ℝ, n6) (𝓡 3) (e ∘ f) y).IsInvertible
    rw [mfderiv_comp y ((he y hy).mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp))]
    apply hi.comp
    change (mfderiv 𝓘(ℝ, n6) (𝓡 3) (Φ ∘ c) y).IsInvertible
    rw [mfderiv_comp y (Φ.mdifferentiable (by simp) (c y))
      ((byl q y).mdifferentiableAt (by simp))]
    exact hΦi.comp (pgd q y)
end adL
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.Geometry.Riemannian.akh Poincare.Analysis.Calculus
namespace PoincareMT
noncomputable def eu7 (p q : aZ) :
    n6 → n6 :=
  fun x => (chartAt (Qa ℝ (Fin 2)) p
    ((chartAt (Qa ℝ (Fin 2)) q).symm x.1), x.2)
theorem pbL (p q : aZ)
    (hpq : ‖(q : Qa ℝ (Fin 3)) - p‖ < 1 / 2) :
    Qk ℝ ∞ (eu7 p q)
      (Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ) := by
  exact ((jfX p q hpq).comp contDiffOn_fst
    (fun _ hx => hx.1)).prodMk contDiffOn_snd
theorem pbN (p q : aZ)
    (hpq : ‖(q : Qa ℝ (Fin 3)) - p‖ < 1 / 2)
    {x : n6}
    (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ) :
    ‖(eu7 p q x).1‖ ≤ 2 := by
  have hx' : ‖x.1‖ < 1 / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  let z := (chartAt (Qa ℝ (Fin 2)) q).symm x.1
  have hdist : ‖(z : Qa ℝ (Fin 3)) - p‖ < 1 := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (z : EuclideanSpace ℝ (Fin 3)) q p).trans
      (add_le_add (nPV q x.1) le_rfl)
    linarith
  have hinner : 0 ≤ ⟪(p : Qa ℝ (Fin 3)), z⟫_ℝ := by
    have h := real_inner_le_norm (p : Qa ℝ (Fin 3)) (p - z)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p,
      norm_sub_rev] at h
    nlinarith
  exact nPW p z hinner
theorem wjB
    (p : aZ) (q : ℕ → aZ)
    (hpq : ∀ i, ‖(q i : Qa ℝ (Fin 3)) - p‖ < 1 / 2)
    {K : Set n6} (hK : Qm K)
    (hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ) :
    ∃ T : Set n6, Qm T ∧
      T ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) 3 ×ˢ univ ∧
      ∀ i, MapsTo (eu7 p (q i)) K T := by
  refine ⟨Metric.closedBall (0 : Qa ℝ (Fin 2)) 2 ×ˢ (Prod.snd '' K),
    (isCompact_closedBall _ _).prod (hK.image continuous_snd), ?_, ?_⟩
  · intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.1).trans_lt (by norm_num)),
      mem_univ _⟩
  · intro i x hx
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using
      pbN      p (q i) (hpq i) (hKU hx),
      by change x.2 ∈ Prod.snd '' K; exact mem_image_of_mem Prod.snd hx⟩
theorem pbM
    (p : aZ) (q : ℕ → aZ)
    (hpq : ∀ i, ‖(q i : Qa ℝ (Fin 3)) - p‖ < 1 / 2)
    {K : Set n6} (hK : Qm K)
    (hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K →
      ‖iteratedFDeriv ℝ m (eu7 p (q i)) x‖ ≤ C := by
  obtain ⟨A, hA⟩ := sB3 p q hpq m
  let L := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_snd : Qy ℝ ∞ (Prod.snd : n6 → ℝ)).continuous_iteratedFDeriv
      (m := m) (by exact_mod_cast le_top)).continuousOn
  let C : ℝ := max (A * ∏ _ : Fin m, ‖L‖) (max D 0)
  have hC : 0 ≤ C := (le_max_right D 0).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro i x hx
  let f := (chartAt (Qa ℝ (Fin 2)) p) ∘
    (chartAt (Qa ℝ (Fin 2)) (q i)).symm
  have hfs : Qt ℝ ∞ f x.1 :=
    (jfX p (q i) (hpq i)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hKU hx).1)
  have hfl : ‖iteratedFDeriv ℝ m (f ∘ L) x‖ ≤ C := by
    rw [dyJ L hfs m]
    exact ((iteratedFDeriv ℝ m f (L x)).norm_compContinuousLinearMap_le
      (fun _ : Fin m => L)).trans
      ((mul_le_mul_of_nonneg_right (hA i x.1 (hKU hx).1)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans (le_max_left _ _))
  change ‖iteratedFDeriv ℝ m (fun y => ((f ∘ L) y, y.2)) x‖ ≤ C
  have wjL : Qt ℝ ∞ (f ∘ L) x := hfs.comp x L.contDiff.contDiffAt
  rw [iteratedFDeriv_prodMk wjL contDiffAt_snd (by exact_mod_cast le_top)]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  apply max_le
  · exact ((iteratedFDeriv ℝ m (f ∘ L) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hfl (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · exact ((iteratedFDeriv ℝ m (Prod.snd : n6 → ℝ) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hD x hx).trans
        ((le_max_left D 0).trans (le_max_right _ _)))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
theorem wjM (p q : aZ)
    (hpq : ‖(q : Qa ℝ (Fin 3)) - p‖ < 1 / 2)
    {x : n6}
    (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ) :
    ((chartAt (Qa ℝ (Fin 2)) p).symm
        (eu7 p q x).1,
      (eu7 p q x).2) =
      ((chartAt (Qa ℝ (Fin 2)) q).symm x.1, x.2) := by
  exact Prod.ext ((chartAt (Qa ℝ (Fin 2)) p).left_inv
    (jfW p q hpq x.1 hx.1).1) rfl
theorem pbO
    (p q : aZ)
    (hpq : ‖(q : Qa ℝ (Fin 3)) - p‖ < 1 / 2)
    {x : n6}
    (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ) :
    (fun y : n6 =>
      ((chartAt (Qa ℝ (Fin 2)) p).symm
          (eu7 p q y).1,
        (eu7 p q y).2)) =ᶠ[𝓝 x]
      (fun y => ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)) := by
  filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds hx] with y hy
  exact wjM p q hpq hy
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qi M] [Qp M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def aLr (A : Set M) (φ : ℝ → ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ N.carrier then φ (N.dD x).2 else if x ∈ A then 0 else 1
theorem gDw (A : Set M) (φ : ℝ → ℝ)
    {x : M} (hx : x ∈ N.carrier) :
    N.aLr A φ x = φ (N.dD x).2 := by
  simp only [aLr, if_pos hx]
private theorem pfZ
    {L : ℝ} (hL : L < N.epsilon⁻¹) {x : M} (hx : x ∉ N.carrier) :
    x ∉ N.cO '' (univ ×ˢ Icc (-L) L) := by
  rintro ⟨z, hz, rfl⟩
  exact hx (N.acj ⟨mem_univ _, by linarith [hz.2.1],
    hz.2.2.trans_lt hL⟩)
private theorem lFW
    {A B : Set M} (hdisj : Disjoint A B)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ B)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : ∀ s ≤ -L, φ s = 0) {x : M} (hxA : x ∈ A)
    (hxK : x ∉ N.cO '' (univ ×ˢ Icc (-L) L)) :
    N.aLr A φ x = 0 := by
  by_cases hx : x ∈ N.carrier
  · rw [N.gDw A φ hx]
    apply hφ
    have hs : (N.dD x).2 ≤ 0 := by
      by_contra hn
      exact Set.disjoint_left.mp hdisj hxA
        (hpos ⟨hx, lt_of_not_ge hn, (N.aa3 x hx).2.2⟩)
    by_contra hn
    apply hxK
    exact ⟨N.dD x, ⟨mem_univ _, (lt_of_not_ge hn).le,
      hs.trans hL.le⟩, N.aif hx⟩
  · simp [aLr, hx, hxA]
private theorem lFX
    {A B : Set M} (hdisj : Disjoint A B)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ A)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : ∀ s, L ≤ s → φ s = 1) {x : M} (hxB : x ∈ B)
    (hxK : x ∉ N.cO '' (univ ×ˢ Icc (-L) L)) :
    N.aLr A φ x = 1 := by
  by_cases hx : x ∈ N.carrier
  · rw [N.gDw A φ hx]
    apply hφ
    have hs : 0 ≤ (N.dD x).2 := by
      by_contra hn
      exact Set.disjoint_left.mp hdisj
        (hneg ⟨hx, (N.aa3 x hx).2.1, lt_of_not_ge hn⟩) hxB
    by_contra hn
    apply hxK
    exact ⟨N.dD x, ⟨mem_univ _, by linarith,
      (lt_of_not_ge hn).le⟩, N.aif hx⟩
  · have hxA : x ∉ A := fun h => Set.disjoint_left.mp hdisj h hxB
    simp [aLr, hx, hxA]
theorem pf0
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ A)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ B)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hs : Qy ℝ ∞ φ) (hzero : ∀ s ≤ -L, φ s = 0)
    (hone : ∀ s, L ≤ s → φ s = 1) :
    Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N.aLr A φ) := by
  intro x
  by_cases hx : x ∈ N.carrier
  · have mJ := contMDiff_snd.contMDiffAt.comp x
      (N.afX.contMDiffAt (N.rO.mem_nhds hx))
    apply (hs.contMDiff.contMDiffAt.comp x mJ).congr_of_eventuallyEq
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.gDw A φ hy
  · have hK := N.aOz (by linarith : -N.epsilon⁻¹ < -L) hLe
    have hxK := N.pfZ hLe hx
    have byb : x ∈ A ∪ B := by
      rw [hcover]
      exact fun hs => hx (N.lFt hs)
    rcases byb with hxA | hxB
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hA.mem_nhds hxA, hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyA hyK
      exact N.lFW hdisj hpos hL hzero hyA hyK
    · apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hB.mem_nhds hxB, hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyB hyK
      exact N.lFX hdisj hneg hL hone hyB hyK
theorem jLy {A : Set M} {φ : ℝ → ℝ}
    (hφ : ∀ s, φ s ∈ Icc 0 1) (x : M) : N.aLr A φ x ∈ Icc 0 1 := by
  unfold aLr
  split_ifs <;> simp_all
theorem wja
    {A B : Set M} (hAc : Qm (closure A))
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ A)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hone : ∀ s, L ≤ s → φ s = 1) :
    Qu (fun x => 1 - N.aLr A φ x) := by
  let K := N.cO '' (univ ×ˢ Icc (-L) L)
  have hK : Qm K := N.aOz (by linarith) hLe
  apply HasCompactSupport.of_support_subset_isCompact (hAc.union hK)
  intro x hx
  by_contra hn
  have hxA : x ∉ A := fun h => hn (Or.inl (subset_closure h))
  have hxK : x ∉ K := fun h => hn (Or.inr h)
  have hxS : x ∉ N.lK := by
    intro hs
    obtain ⟨hc, hz⟩ := (N.aDr x).mp hs
    apply hxK
    exact ⟨N.dD x, ⟨mem_univ _, by simpa [hz] using hL.le,
      by simpa [hz] using hL.le⟩, N.aif hc⟩
  have hxB : x ∈ B := by
    have hc : x ∈ A ∪ B := by rwa [hcover]
    exact hc.resolve_left hxA
  have heq := N.lFX hdisj hneg hL hone hxB hxK
  exact hx (by simp only [heq, sub_self])
theorem wjb
    {A B : Set M} (hBc : Qm (closure B))
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ B)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hzero : ∀ s ≤ -L, φ s = 0) : Qu (N.aLr A φ) := by
  let K := N.cO '' (univ ×ˢ Icc (-L) L)
  have hK : Qm K := N.aOz (by linarith) hLe
  apply HasCompactSupport.of_support_subset_isCompact (hBc.union hK)
  intro x hx
  by_contra hn
  have hxB : x ∉ B := fun h => hn (Or.inl (subset_closure h))
  have hxK : x ∉ K := fun h => hn (Or.inr h)
  have hxS : x ∉ N.lK := by
    intro hs
    obtain ⟨hc, hz⟩ := (N.aDr x).mp hs
    apply hxK
    exact ⟨N.dD x, ⟨mem_univ _, by simpa [hz] using hL.le,
      by simpa [hz] using hL.le⟩, N.aif hc⟩
  have hxA : x ∈ A := by
    have hc : x ∈ A ∪ B := by rwa [hcover]
    exact hc.resolve_right hxB
  exact hx (N.lFW hdisj hpos hL hzero hxA hxK)
theorem pf4 (D : aO g) (A : Set M)
    {φ : ℝ → ℝ} (hφ : Qy ℝ ∞ φ) {x : M} (hx : x ∈ N.carrier) :
    D.gradient (N.aLr A φ) x =
      deriv φ (N.dD x).2 •
        D.gradient (fun y => (N.dD y).2) x := by
  have he : N.aLr A φ =ᶠ[𝓝 x] N.boK φ := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    rw [N.gDw A φ hy, N.es1 φ hy]
  have hg : D.gradient (N.aLr A φ) x = D.gradient (N.boK φ) x := by
    unfold aO.gradient mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
  rw [hg, N.fgU D hφ hx]
theorem pf5
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ A)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ B)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hzero : ∀ s ≤ -L, φ s = 0) (hone : ∀ s, L ≤ s → φ s = 1)
    {x : M} (hx : x ∉ N.carrier) :
    ∃ c : ℝ, N.aLr A φ =ᶠ[𝓝 x] fun _ => c := by
  have hK := N.aOz (by linarith : -N.epsilon⁻¹ < -L) hLe
  have hxK := N.pfZ hLe hx
  have byb : x ∈ A ∪ B := by
    rw [hcover]
    exact fun hs => hx (N.lFt hs)
  rcases byb with hxA | hxB
  · refine ⟨0, ?_⟩
    filter_upwards [hA.mem_nhds hxA, hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyA hyK
    exact N.lFW hdisj hpos hL hzero hyA hyK
  · refine ⟨1, ?_⟩
    filter_upwards [hB.mem_nhds hxB, hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyB hyK
    exact N.lFX hdisj hneg hL hone hyB hyK
theorem wjc
    (N₂ : d9 g) {A₁ A₂ : Set M} {φ₁ φ₂ : ℝ → ℝ}
    (hc₁ : Qu (fun x => 1 - N.aLr A₁ φ₁ x))
    (hc₂ : Qu (fun x => 1 - N₂.aLr A₂ φ₂ x)) :
    Qu (fun x => N.aLr A₁ φ₁ x -
      N₂.aLr A₂ φ₂ x) := by
  have heq : (fun x => N.aLr A₁ φ₁ x -
      N₂.aLr A₂ φ₂ x) =
      (fun x => (1 - N₂.aLr A₂ φ₂ x) -
        (1 - N.aLr A₁ φ₁ x)) := by
    funext x
    ring
  rw [heq]
  exact hc₂.sub hc₁
theorem wjd
    (N₂ : d9 g) {A₁ A₂ : Set M} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ∀ s, φ₁ s ∈ Icc 0 1) (hφ₂ : ∀ s, φ₂ s ∈ Icc 0 1)
    (hdisj : Disjoint N.carrier N₂.carrier)
    (hinner : N.carrier ⊆ A₂) (o9 : Disjoint A₁ N₂.carrier)
    (ake : A₁ ⊆ A₂) (x : M) :
    0 ≤ N.aLr A₁ φ₁ x - N₂.aLr A₂ φ₂ x := by
  by_cases hx₁ : x ∈ N.carrier
  · have hx₂ : x ∉ N₂.carrier := fun h => Set.disjoint_left.mp hdisj hx₁ h
    have hzero : N₂.aLr A₂ φ₂ x = 0 := by
      simp [aLr, hx₂, hinner hx₁]
    rw [hzero, sub_zero]
    exact (N.jLy hφ₁ x).1
  · by_cases hx₂ : x ∈ N₂.carrier
    · have hxA : x ∉ A₁ := fun h => Set.disjoint_left.mp o9 h hx₂
      have hone : N.aLr A₁ φ₁ x = 1 := by
        simp [aLr, hx₁, hxA]
      rw [hone]
      exact sub_nonneg.mpr (N₂.jLy hφ₂ x).2
    · by_cases lFY : x ∈ A₁
      · simp [aLr, hx₁, hx₂, lFY, ake lFY]
      · have hle := (N₂.jLy (A := A₂) hφ₂ x).2
        simpa [aLr, hx₁, lFY] using sub_nonneg.mpr hle
end PoincareMT.d9
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
def ioo (q : aZ) (p : n6)
    (a : Fin 3) :
    aiK ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2) :=
  (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1
    (oK a).1, (oK a).2)
theorem dRn (q : aZ) (p : n6)
    (a b : Fin 3) :
    a6J.inner
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)
      (ioo q p a) (ioo q p b) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p a b := by
  rw [b6z]
  rfl
theorem wil (q : aZ)
    (p : n6) : LinearIndependent ℝ (ioo q p) := by
  let : Bundle.RiemannianBundle (aiK : e8 → Type _) :=
    ⟨a6J.toRiemannianMetric⟩
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
  have a99 : Matrix.gram ℝ (ioo q p) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p := by
    ext a b
    exact dRn q p a b
  rw [a99]
  exact fSJ (by norm_num) q p
def ctJ (q : aZ) (p : n6) :
    Module.Basis (Fin 3) ℝ
      (aiK ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) :=
  basisOfLinearIndependentOfCardEqFinrank (wil q p)
    (by change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ); simp)
@[simp] theorem cgj (q : aZ)
    (p : n6) (a : Fin 3) :
    ctJ q p a = ioo q p a :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qp M]
  [T2Space M] [T3Space M]
namespace d9
variable {g : RiemannianMetric 3 M} (N : d9 g)
noncomputable def azh : abl :=
  fun z v w ↦ N.scale⁻¹ ^ 2 * oP g N.cO z v w
theorem esV :
    acF N.epsilon 0 N.azh := by
  change acF N.epsilon 0
    (fun z v w ↦ N.scale⁻¹ ^ 2 * oP g N.cO z v w)
  exact N.aj0.close
theorem pfM
    {g : RiemannianMetric 3 M} (N : d9 g)
    {z : e8} (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        N.azh 0
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) < N.epsilon ^ 2 := by
  rcases esV N with ⟨_, ⟨bound, hbound, nQ⟩⟩
  have hterm :
      akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh 0
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ≤
        ah1 0 N.azh ⌊N.epsilon⁻¹⌋₊ z := by
    dsimp only [ah1]
    apply Finset.single_le_sum (f := fun k =>
      akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
    · intro k hk
      exact cl6 z.1
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2))
    · simp
  have fkr := nQ z hz
  dsimp [ah1] at hterm fkr
  exact lt_of_le_of_lt hterm (lt_of_le_of_lt fkr hbound)
end d9
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem wiy :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ (z : e8), z ∈ N.acG →
    ∀ (v w : TangentSpace (𝓡 3) z),
      g.inner (N.cO z)
        (mfderiv (𝓡 3) (𝓡 3) N.cO z v)
        (mfderiv (𝓡 3) (𝓡 3) N.cO z w) =
      oP g N.cO z
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) aLm.symm z v)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) aLm.symm z w) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  intro z hz v w
  let e := aLm
  have hh := mfderiv_comp z
    ((N.acz.contMDiffAt (N.aJf.mem_nhds hz)).mdifferentiableAt
      (by simp)) (e.symm.contMDiff.mdifferentiable (by simp) z)
  change mfderiv (𝓡 3) (𝓡 3) N.cO z = _ at hh
  change g.inner _ _ _ = g.inner _ _ _
  rw [hh]
  rfl
theorem lC5
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ z ∈ N.acG, ∀ v : aiK z,
      a ^ 2 * ada 0 z v v ≤
          oP g N.cO z v v ∧
        oP g N.cO z v v ≤
          b ^ 2 * ada 0 z v v) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ z ∈ N.acG, ∀ v : TangentSpace (𝓡 3) z,
      a * aHr.cV z v ≤
          g.cV (N.cO z) (mfderiv (𝓡 3) (𝓡 3) N.cO z v) ∧
        g.cV (N.cO z) (mfderiv (𝓡 3) (𝓡 3) N.cO z v) ≤
          b * aHr.cV z v := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  intro z hz v
  have hh := hbound z hz
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) aLm.symm z v)
  rw [← lFP z v v, ← N.wiy z hz v v] at hh
  unfold RiemannianMetric.cV
  constructor
  · simpa only [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha] using Real.sqrt_le_sqrt hh.1
  · simpa only [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb] using Real.sqrt_le_sqrt hh.2
theorem wiz :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ x ∈ N.carrier, ∀ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) (𝓡 3) N.cO (N.dD x)
        (mfderiv (𝓡 3) (𝓡 3) N.dD x v) = v := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  intro x hx v
  have hh := mfderiv_comp x
    ((N.fSE.contMDiffAt
      (N.aJf.mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp))
    ((N.iom.contMDiffAt (N.rO.mem_nhds hx)).mdifferentiableAt
      (by simp))
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.aif hy
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
theorem pfO {a : ℝ} (ha : 0 < a) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    (∀ z ∈ N.acG, ∀ v : TangentSpace (𝓡 3) z,
      a * aHr.cV z v ≤
        g.cV (N.cO z) (mfderiv (𝓡 3) (𝓡 3) N.cO z v)) →
    ∀ x ∈ N.carrier, ∀ v : TangentSpace (𝓡 3) x,
      aHr.cV (N.dD x)
        (mfderiv (𝓡 3) (𝓡 3) N.dD x v) ≤ a⁻¹ * g.cV x v := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  intro hbound x hx v
  have hh := hbound (N.dD x) (N.aa3 x hx)
    (mfderiv (𝓡 3) (𝓡 3) N.dD x v)
  rw [N.wiz x hx v, N.aif hx] at hh
  exact (le_inv_mul_iff₀ ha).mpr hh
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem jBM (N : d9 g) (D : aO g) :
    N.connection.aF N.center = D.aF N.center := by
  unfold aO.aF aO.e4
  simp_rw [N.connection.bHY D N.center]
theorem pfG (D : aO g)
    {K : Set M} (hK : Qm K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ N : d9 g, N.center ∈ K → ρ ≤ N.scale := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image D.ayr.continuousOn
  let C : ℝ := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C ^ (-1 / 2 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro N hN
  have hscalar : 0 < D.aF N.center := by
    rw [← N.jBM D]
    exact N.aiy
  have hbound : D.aF N.center ≤ C :=
    (hB (mem_image_of_mem _ hN)).trans (le_max_left _ _)
  rw [N.aye, N.jBM D]
  exact Real.rpow_le_rpow_of_nonpos hscalar hbound (by norm_num)
theorem whL
    [CompactSpace M] (D : aO g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ N : d9 g, ρ ≤ N.scale := by
  obtain ⟨ρ, hρ, hbound⟩ :=
    pfG D (K := (Set.univ : Set M)) isCompact_univ
  refine ⟨ρ, hρ, ?_⟩
  intro N
  exact hbound N (Set.mem_univ N.center)
theorem pfF
    (D : aO g) {ι : Type*} {l : Filter ι}
    (N : ι → d9 g)
    (jg : Tendsto (fun i => (N i).scale) l (𝓝 0))
    {K : Set M} (hK : Qm K) :
    ∀ᶠ i in l, (N i).center ∉ K := by
  obtain ⟨ρ, hρ, hbound⟩ := pfG D hK
  filter_upwards [jg.eventually_lt_const hρ] with i hi
  exact fun hmem => (not_lt_of_ge (hbound (N i) hmem)) hi
theorem whK
    (D : aO g) (ε : ℝ)
    (cQ : ¬ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ N : d9 g, N.epsilon = ε → ρ ≤ N.scale) :
    ∃ N : ℕ → d9 g,
      (∀ i, (N i).epsilon = ε) ∧
      Tendsto (fun i => (N i).scale) atTop (𝓝 0) ∧
      ∀ K : Set M, Qm K → ∀ᶠ i in atTop, (N i).center ∉ K := by
  classical
  have atG (i : ℕ) : ∃ N : d9 g,
      N.epsilon = ε ∧ N.scale < 1 / ((i : ℝ) + 1) := by
    by_contra h
    push Not at h
    apply cQ
    exact ⟨1 / ((i : ℝ) + 1), by positivity, h⟩
  choose N hε jg using atG
  have htendsto : Tendsto (fun i => (N i).scale) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (N i).iO.le) (fun i => (jg i).le)
  exact ⟨N, hε, htendsto, fun K hK =>
    pfF D N htendsto hK⟩
end PoincareMT.d9
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.aaI.Bootstrap
variable {D E V : Type*} [Qh D] [Qs ℝ D]
  [Qh E] [Qs ℝ E]
  [Qh V] [Qs ℝ V]
def clv {α : Type*} (l : Filter α) (S : α → Set D)
    (f : α → D → E) (m : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in l, ∀ x ∈ S a, ‖iteratedFDeriv ℝ m (f a) x‖ ≤ B
theorem clv.bp8 {α : Type*} {l : Filter α} {S : α → Set D}
    {f : α → D → E} {m : ℕ} (h : ∀ j ≤ m, clv l S f j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in l, ∀ j ≤ m, ∀ x ∈ S a,
      ‖iteratedFDeriv ℝ j (f a) x‖ ≤ B := by
  classical
  choose B hB hbound using fun j : Fin (m + 1) => h j (by omega)
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  filter_upwards [eventually_all.mpr hbound] with a ha j hj x hx
  let i : Fin (m + 1) := ⟨j, by omega⟩
  exact (ha i x hx).trans (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ i))
theorem clv.comp {α : Type*} {l : Filter α} {S : α → Set D}
    {f : α → D → E} {g : E → V} {Ω K : Set E} {m : ℕ}
    (hΩ : IsOpen Ω) (hg : Qk ℝ ∞ g Ω)
    (hK : Qm K) (hKΩ : K ⊆ Ω)
    (hf : ∀ a x, x ∈ S a → Qt ℝ ∞ (f a) x)
    (hrange : ∀ᶠ a in l, MapsTo (f a) (S a) K)
    (hbound : ∀ j ≤ m, clv l S f j) :
    clv l S (fun a => g ∘ f a) m := by
  classical
  have hout (j : Fin (m + 1)) : ∃ A : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ (j : ℕ) g x‖ ≤ A :=
    hK.exists_bound_of_continuousOn (fun x hx =>
      ((hg.contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousWithinAt)
  choose A hA using hout
  let C : ℝ := ∑ j, max (A j) 0
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  obtain ⟨B, hB, hb⟩ := clv.bp8 hbound
  refine ⟨m.factorial * C * (max B 1) ^ m, by positivity, ?_⟩
  filter_upwards [hrange, hb] with a ha hba x hx
  apply Poincare.Analysis.Calculus.cyN
    (hf a x hx) (hg.contDiffAt (hΩ.mem_nhds (hKΩ (ha hx)))) m
  · intro j hj
    let i : Fin (m + 1) := ⟨j, by omega⟩
    exact (hA i _ (ha hx)).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_right (A k) 0) (Finset.mem_univ i)))
  · intro j hj hjm
    exact (hba j hjm x hx).trans ((le_max_left _ _).trans
      (le_self_pow₀ (le_max_right B 1) (Nat.ne_of_gt hj)))
theorem zmM {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, Qh (F i)] [∀ i, Qs ℝ (F i)]
    {f : D → (i : ι) → F i} {x : D} (hf : Qt ℝ ∞ f x)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i, ‖iteratedFDeriv ℝ m (fun y => f y i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have heq := congrArg (fun T => T v)
    ((ContinuousLinearMap.proj i).iteratedFDeriv_comp_left hf
      (i := m) (by exact_mod_cast le_top))
  change ‖(iteratedFDeriv ℝ m f x) v i‖ ≤ _
  change (iteratedFDeriv ℝ m (fun y => f y i) x) v =
    (iteratedFDeriv ℝ m f x) v i at heq
  rw [← heq]
  exact ((iteratedFDeriv ℝ m (fun y => f y i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound i) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
theorem clv.pi {α ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, Qh (F i)] [∀ i, Qs ℝ (F i)]
    {l : Filter α} {S : α → Set D} {f : α → D → (i : ι) → F i} {m : ℕ}
    (hf : ∀ a x, x ∈ S a → Qt ℝ ∞ (f a) x)
    (hbound : ∀ i, clv l S (fun a x => f a x i) m) :
    clv l S f m := by
  classical
  choose B hB hb using hbound
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  filter_upwards [eventually_all.mpr hb] with a ha x hx
  apply zmM (hf a x hx) m (Finset.sum_nonneg (fun i _ => hB i))
  intro i
  exact (ha i x hx).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))
end PoincareMT.aaI.Bootstrap
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem uRC
    (g : RiemannianMetric n M) (x : M)
    (L : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) x)
    (v w : Qa ℝ (Fin n)) :
    inner ℝ (aSO g x L v) w = g.inner x (L v) (L w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ
    ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm
      (((g.inner x).bilinearComp L L) v)) w = _
  exact InnerProductSpace.toDual_symm_apply
private theorem oI9
    (g : RiemannianMetric n M) (x : M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    aSO g x L =
      ∑ i : Fin n, ∑ j : Fin n,
        g.inner x (L (b0 i)) (L (b0 j)) •
          InnerProductSpace.rankOne ℝ (b0 i) (b0 j) := by
  classical
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext
  intro v
  have hcoeff (i : Fin n) :
      inner ℝ (b0 i) (aSO g x L v) =
        ∑ j, g.inner x (L (b0 i)) (L (b0 j)) * inner ℝ (b0 j) v := by
    rw [real_inner_comm, uRC, g.symm]
    calc
      _ = g.inner x (L (b0 i)) (L (∑ j, inner ℝ (b0 j) v • b0 j)) := by
        rw [b0.sum_repr']
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc
    _ = ∑ i, inner ℝ (b0 i) (aSO g x L v) • b0 i :=
      (b0.sum_repr' _).symm
    _ = ∑ i, (∑ j, g.inner x (L (b0 i)) (L (b0 j)) * inner ℝ (b0 j) v) • b0 i := by
      simp only [hcoeff]
    _ = _ := by
      simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
        Finset.sum_smul, smul_smul, b0]
private theorem oJa
    (g : RiemannianMetric n M) (x : M)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    (hON : ∀ i j : Fin n,
      g.inner x (e (EuclideanSpace.basisFun (Fin n) ℝ i))
          (e (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        if i = j then (1 : ℝ) else 0) :
    aSO g x e.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  classical
  rw [oI9]
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearEquiv.coe_coe, hON, ContinuousLinearMap.id_apply]
  simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
private theorem uRD
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    HasDerivAt
      (fun s ↦ aSO (F.metric s) x e.toContinuousLinearMap)
      (∑ i : Fin n, ∑ j : Fin n,
        (-2 * (F.connection t).e4 x (e (b0 i)) (e (b0 j))) •
          InnerProductSpace.rankOne ℝ (b0 i) (b0 j)) t := by
  classical
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      ((F.equation t (interior_subset ht) x (e (b0 i)) (e (b0 j))).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).smul_const
          (InnerProductSpace.rankOne ℝ (b0 i) (b0 j))))
  simpa only [oI9, ContinuousLinearEquiv.coe_coe, b0] using h
private theorem uRE
    (A : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {A' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {t : ℝ} (hA : Ja A A' t)
    (hAt : A t = ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)))
    (hInv : ∀ s, (A s).IsInvertible) :
    Ja (fun s ↦ (A s).inverse) (-A') t := by
  let E := Qa ℝ (Fin n)
  let K : ℝ → E →L[ℝ] E := fun s ↦ (A s).inverse
  have hKd : DifferentiableAt ℝ K t :=
    (((hInv t).contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)).comp
      t hA.differentiableAt
  have hKt : K t = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    have h := (hInv t).self_apply_inverse v
    change A t (K t v) = v at h
    simpa only [hAt, ContinuousLinearMap.id_apply] using h
  have hprod : (fun s ↦ (A s).comp (K s)) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    exact (hInv s).self_apply_inverse v
  have hd := hA.clm_comp (E := E) (F := E) (G := E) hKd.hasDerivAt
  rw [hprod] at hd
  have hz := hd.unique (hasDerivAt_const t (ContinuousLinearMap.id ℝ E))
  rw [hAt, hKt, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at hz
  have hderiv : deriv K t = -A' := eq_neg_of_add_eq_zero_right hz
  exact hKd.hasDerivAt.congr_deriv hderiv
set_option backward.isDefEq.respectTransparency false in
theorem uRF
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x)
    (hON : ∀ i j : Fin n,
      (F.metric t).inner x (e (EuclideanSpace.basisFun (Fin n) ℝ i))
          (e (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        if i = j then (1 : ℝ) else 0)
    (i j : Fin n) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    HasDerivAt
      (fun s ↦ aXd (F.metric s) x e.toContinuousLinearMap i j)
      (2 * (F.connection t).e4 x (e (b0 i)) (e (b0 j))) t := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let A : ℝ → E →L[ℝ] E := fun s ↦ aSO (F.metric s) x e.toContinuousLinearMap
  have hAt : A t = ContinuousLinearMap.id ℝ E :=
    oJa (F.metric t) x e hON
  have h := uRE A
    (uRD F ht x e) hAt
    (fun s ↦ c0v (F.metric s) x e)
  have he := (hasDerivAt_const t (innerSL ℝ (b0 i))).clm_apply (F := E) (G := ℝ)
    (h.clm_apply (F := E) (G := E) (hasDerivAt_const t (b0 j)))
  have he' : HasDerivAt
      (fun s ↦ aXd (F.metric s) x e.toContinuousLinearMap i j)
      (inner ℝ (b0 i) ((-∑ k : Fin n, ∑ l : Fin n,
        (-2 * (F.connection t).e4 x (e (b0 k)) (e (b0 l))) •
          InnerProductSpace.rankOne ℝ (b0 k) (b0 l)) (b0 j))) t := by
    convert! he using 1
    simp only [zero_apply, zero_add, map_zero, add_zero]
    rfl
  apply he'.congr_deriv
  simp only [neg_apply, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_neg_right,
    inner_sum, inner_smul_right, b0.inner_eq_ite]
  simp [b0]
private theorem uRG {r n : ℕ}
    (a b : Fin r → Fin n) :
    (∏ j : Fin r, if a j = b j then (1 : ℝ) else 0) =
      if a = b then (1 : ℝ) else 0 := by
  classical
  have he : (∀ j, a j = b j) ↔ a = b := ⟨funext, fun h j ↦ congrFun h j⟩
  rw [Fintype.prod_boole]
  simp only [he]
private theorem uRH {r n : ℕ}
    (a b : Fin r → Fin n) (j : Fin r) :
    (∏ k ∈ Finset.univ.erase j, if a k = b k then (1 : ℝ) else 0) =
      if (∀ k : Fin r, k ≠ j → a k = b k) then (1 : ℝ) else 0 := by
  classical
  rw [Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
private theorem uRI {r n : ℕ}
    (a : Fin r → Fin n) (j : Fin r) (l : Fin n) :
    (Equiv.piSplitAt j (fun _ : Fin r ↦ Fin n)).symm
        (l, fun k : {k : Fin r // k ≠ j} ↦ a k) =
      Function.update a j l := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hk]
private theorem uRJ {r n : ℕ}
    (a : Fin r → Fin n) (Q : (Fin r → Fin n) → ℝ) :
    (∑ b : Fin r → Fin n,
      Q b * ∏ j : Fin r, if a j = b j then (1 : ℝ) else 0) = Q a := by
  classical
  simp [uRG]
private theorem uRK {r n : ℕ}
    (a : Fin r → Fin n) (j : Fin r)
    (Q : (Fin r → Fin n) → ℝ) (R : Fin n → ℝ) :
    (∑ b : Fin r → Fin n,
      Q b * R (b j) *
        ∏ k ∈ Finset.univ.erase j,
          if a k = b k then (1 : ℝ) else 0) =
      ∑ l : Fin n, Q (Function.update a j l) * R l := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin r ↦ Fin n)
  let a' : {k : Fin r // k ≠ j} → Fin n := fun k ↦ a k
  let f : (Fin r → Fin n) → ℝ := fun b ↦
    Q b * R (b j) * ∏ k ∈ Finset.univ.erase j, if a k = b k then (1 : ℝ) else 0
  have hmatch (l : Fin n) (c : {k : Fin r // k ≠ j} → Fin n) :
      (∀ k : Fin r, k ≠ j → a k = (e.symm (l, c)) k) ↔ a' = c := by
    constructor
    · intro h
      funext k
      simpa only [e, Equiv.piSplitAt_symm_apply, dif_neg k.2] using h k k.2
    · intro h k hk
      have hc := congrFun h ⟨k, hk⟩
      simpa only [e, Equiv.piSplitAt_symm_apply, dif_neg hk] using hc
  change (∑ b, f b) = _
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  calc
    (∑ c, f (e.symm (l, c))) =
        ∑ c, if a' = c then Q (e.symm (l, c)) * R l else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp only [f]
      rw [uRH]
      simp only [hmatch]
      have hj : e.symm (l, c) j = l := by simp [e, Equiv.piSplitAt]
      rw [hj]
      split_ifs <;> simp
    _ = Q (e.symm (l, a')) * R l := by simp
    _ = Q (Function.update a j l) * R l := by
      rw [show e.symm (l, a') = Function.update a j l from uRI a j l]
set_option maxHeartbeats 800000 in
private theorem uRL {r n : ℕ}
    (C : ℝ → (Fin r → Fin n) → ℝ)
    (H : ℝ → Fin n → Fin n → ℝ)
    (P : (Fin r → Fin n) → ℝ) (R : Fin n → Fin n → ℝ)
    {t : ℝ}
    (hC : ∀ a, Ja (fun s => C s a) (P a) t)
    (hH : ∀ i j, Ja (fun s => H s i j) (2 * R i j) t)
    (hHt : ∀ i j, H t i j = if i = j then (1 : ℝ) else 0) :
    Ja
      (fun s => ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        C s a * C s b * ∏ j : Fin r, H s (a j) (b j))
      (2 * (∑ a : Fin r → Fin n, C t a * P a) +
        2 * (∑ j : Fin r, ∑ a : Fin r → Fin n, ∑ l : Fin n,
          R (a j) l * C t a * C t (Function.update a j l))) t := by
  classical
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      ((hC a).mul (hC b)).mul
        (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hH (a j) (b j)))))
  apply hd.congr_deriv
  simp only [hHt, smul_eq_mul, Pi.mul_apply]
  have hcoeff (a : Fin r → Fin n) :
      (∑ b : Fin r → Fin n,
        (P a * C t b + C t a * P b) *
          ∏ j : Fin r, if a j = b j then (1 : ℝ) else 0) =
        2 * (C t a * P a) := by
    rw [uRJ]
    ring
  have aFt (a : Fin r → Fin n) (j : Fin r) :
      (∑ b : Fin r → Fin n, C t a * C t b *
        ((∏ k ∈ Finset.univ.erase j, if a k = b k then (1 : ℝ) else 0) *
          (2 * R (a j) (b j)))) =
        2 * (∑ l : Fin n, R (a j) l * C t a * C t (Function.update a j l)) := by
    calc
      _ = (2 * C t a) * (∑ b : Fin r → Fin n,
          C t b * R (a j) (b j) *
            ∏ k ∈ Finset.univ.erase j, if a k = b k then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        rw [uRK]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  calc
    _ = ∑ a : Fin r → Fin n,
        (2 * (C t a * P a) +
          2 * (∑ j : Fin r, ∑ l : Fin n,
            R (a j) l * C t a * C t (Function.update a j l))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_add_distrib, hcoeff]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Finset.mul_sum] using aFt a j
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
private theorem uRM (x : M) :
    Module.finrank ℝ (Qb (𝓡 n) x) = n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
  simp
private theorem uRN
    (g : RiemannianMetric n M) (x : M)
    (hd : Module.finrank ℝ (Qb (𝓡 n) x) = n) :
    ∃ e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x,
      ∀ i : Fin n,
        e (EuclideanSpace.basisFun (Fin n) ℝ i) =
          g.orthonormalBasis x (Fin.cast hd.symm i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let bn := b.reindex (finCongr hd)
  refine ⟨bn.repr.symm.toContinuousLinearEquiv, ?_⟩
  intro i
  change bn.repr.symm (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [EuclideanSpace.basisFun_apply, bn.repr_symm_single]
  exact b.reindex_apply (finCongr hd) i
private theorem oJb {r d n : ℕ} (h : d = n)
    (Q : (Fin r → Fin d) → ℝ) :
    (∑ a : Fin r → Fin n, Q (fun i => Fin.cast h.symm (a i))) =
      ∑ a : Fin r → Fin d, Q a := by
  cases h
  rfl
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem lho
    (F : bY n M J) {r : ℕ}
    (T : ℝ → r6 n M r)
    (hT : ∀ s, vX (T s))
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (P : (Fin r → TangentSpace (𝓡 n) x) → ℝ)
    (aLS : ∀ v, HasDerivAt (fun s => T s x v) (P v) t) :
    let b := (F.metric t).orthonormalBasis x
    let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
    HasDerivAt (fun s => ((F.metric s).acp (T s) x) ^ 2)
      (2 * (∑ a : Fin r → Fin d,
        T t x (fun i => b (a i)) * P (fun i => b (a i))) +
        2 * (∑ j : Fin r, ∑ a : Fin r → Fin d, ∑ l : Fin d,
          (F.connection t).e4 x (b (a j)) (b l) *
            T t x (fun i => b (a i)) *
            T t x (fun i => b (Function.update a j l i)))) t := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  have hd : d = n := uRM x
  obtain ⟨e, he⟩ := uRN (F.metric t) x hd
  have hON (i j : Fin n) :
      (F.metric t).inner x (e (b0 i)) (e (b0 j)) =
        if i = j then (1 : ℝ) else 0 := by
    rw [he, he]
    change inner ℝ (b (Fin.cast hd.symm i)) (b (Fin.cast hd.symm j)) = _
    simp only [b.inner_eq_ite, Fin.cast_inj]
  let C : ℝ → (Fin r → Fin n) → ℝ := fun s a => T s x (fun i => e (b0 (a i)))
  let H : ℝ → Fin n → Fin n → ℝ :=
    fun s i j => aXd (F.metric s) x e.toContinuousLinearMap i j
  let R : Fin n → Fin n → ℝ := fun i j => (F.connection t).e4 x (e (b0 i)) (e (b0 j))
  have hC (a : Fin r → Fin n) : HasDerivAt (fun s => C s a)
      (P (fun i => e (b0 (a i)))) t := aLS _
  have hH (i j : Fin n) : HasDerivAt (fun s => H s i j) (2 * R i j) t :=
    uRF F ht x e hON i j
  have hHt (i j : Fin n) : H t i j = if i = j then (1 : ℝ) else 0 := by
    change inner ℝ (b0 i)
      ((aSO (F.metric t) x e.toContinuousLinearMap).inverse (b0 j)) = _
    rw [oJa (F.metric t) x e hON,
      ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    exact b0.inner_eq_ite i j
  have h := uRL C H
    (fun a => P (fun i => e (b0 (a i)))) R hC hH hHt
  have hnorm : (fun s => ((F.metric s).acp (T s) x) ^ 2) =
      (fun s => ∑ a : Fin r → Fin n, ∑ a' : Fin r → Fin n,
        C s a * C s a' * ∏ j : Fin r, H s (a j) (a' j)) := by
    funext s
    exact fMm (F.metric s) (T s) x ((hT s).1 x) e
  rw [hnorm]
  apply h.congr_deriv
  dsimp only [C, R, b0]
  simp only [he]
  have bCc (a : Fin r → Fin n) (j : Fin r) (l : Fin n) :
      (fun i => b (Fin.cast hd.symm (Function.update a j l i))) =
        (fun i => b (Function.update (fun i => Fin.cast hd.symm (a i)) j
          (Fin.cast hd.symm l) i)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  dsimp only [b] at bCc
  congr 1
  · exact congrArg (fun z : ℝ => 2 * z)
      (oJb hd (fun a : Fin r → Fin d =>
        T t x (fun i => b (a i)) * P (fun i => b (a i))))
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ a : Fin r → Fin n, ∑ l : Fin d,
          (F.connection t).e4 x (b (Fin.cast hd.symm (a j))) (b l) *
            T t x (fun i => b (Fin.cast hd.symm (a i))) *
            T t x (fun i => b (Function.update (fun i => Fin.cast hd.symm (a i)) j l i)) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [bCc]
        exact (finCongr hd.symm).sum_comp (fun l : Fin d =>
          (F.connection t).e4 x (b (Fin.cast hd.symm (a j))) (b l) *
            T t x (fun i => b (Fin.cast hd.symm (a i))) *
            T t x (fun i => b (Function.update (fun i => Fin.cast hd.symm (a i)) j l i)))
      _ = _ := oJb hd (fun a : Fin r → Fin d =>
        ∑ l : Fin d, (F.connection t).e4 x (b (a j)) (b l) *
          T t x (fun i => b (a i)) * T t x (fun i => b (Function.update a j l i)))
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem oK3
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b : ℝ}
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hab : a ≤ b) :
    g.edist (γ a) (γ b) ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) (γ a) (γ b) ≤
    Manifold.pathELength (𝓡 n) γ a b
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
private theorem ibY
    (g : RiemannianMetric n M) (x y z : M) :
    g.edist x z ≤ g.edist x y + g.edist y z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle
private theorem uW9
    (g : RiemannianMetric n M) {x y : M} {L : ℝ≥0∞}
    (hxy : g.edist x y < L) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧ g.pathELength γ 0 1 < L := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hL, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hxy zero_lt_one
  exact ⟨γ, h0, h1, hγ, hL⟩
private theorem liV [T2Space M]
    (g : RiemannianMetric n M) (p : M) :
    Qq (fun x => g.edist p x) := by
  let : Jd M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  exact continuous_const.edist continuous_id
theorem uXa [T2Space M]
    (g0 g1 : RiemannianMetric n M) (p x : M) {r q C L : ℝ}
    (hq : 0 ≤ q) (hC : 0 < C) (hL : 0 < L)
    (aby : q + C * L < r)
    (hcomp : ∀ y, y ∈ g0.ball p r → ∀ v : Qb (𝓡 n) y,
      g0.cV y v ≤ C * g1.cV y v)
    (hx : x ∈ g0.ball p q) :
    g1.ball x L ⊆ g0.ball p (q + C * L) := by
  intro y hy
  change g1.edist x y < ENNReal.ofReal L at hy
  obtain ⟨γ, hγ0, hγ1, aFm, caR⟩ :=
    uW9 g1 hy
  let Q : ℝ := q + C * L
  let A : Set ℝ := {s | g0.edist p (γ s) ≤ ENNReal.ofReal Q}
  have a3W : 0 < Q := by
    dsimp [Q]
    nlinarith [mul_pos hC hL]
  have hQr : Q < r := by simpa [Q] using aby
  have cy4 : IsClosed (A ∩ Icc 0 1) := by
    have hcont : Qq (fun s => g0.edist p (γ s)) :=
      (liV g0 p).comp aFm.continuous
    exact (isClosed_le hcont continuous_const).inter isClosed_Icc
  have a5e : (0 : ℝ) ∈ A := by
    have hx' : g0.edist p x < ENNReal.ofReal q := hx
    have hqQ : ENNReal.ofReal q ≤ ENNReal.ofReal Q := by
      exact ENNReal.ofReal_le_ofReal (le_of_lt (by
        dsimp [Q]
        nlinarith [mul_pos hC hL]))
    change g0.edist p (γ 0) ≤ ENNReal.ofReal Q
    rw [hγ0]
    exact (hx'.le.trans hqQ)
  have hstep : ∀ t ∈ Ico (0 : ℝ) 1, Icc 0 t ⊆ A → A ∈ 𝓝[>] t := by
    intro t ht hprefix
    have uXb : MapsTo γ (Icc 0 t) (g0.ball p r) := by
      intro s hs
      have hsA : s ∈ A := hprefix hs
      change g0.edist p (γ s) < ENNReal.ofReal r
      exact (show g0.edist p (γ s) ≤ ENNReal.ofReal Q from hsA).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hQr)
    have liW := dxh g0 g1
      (C := C) hC.le hcomp γ uXb
    have uXc : g1.pathELength γ 0 t ≤ g1.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g1.toRiemannianMetric⟩
      exact Manifold.pathELength_mono le_rfl ht.2.le
    have uXd : g1.pathELength γ 0 t < ENNReal.ofReal L :=
      uXc.trans_lt caR
    have abK :
        ENNReal.ofReal C * g1.pathELength γ 0 t <
          ENNReal.ofReal C * ENNReal.ofReal L := by
      simpa [mul_comm] using ENNReal.mul_lt_mul_left
        (a := ENNReal.ofReal C) (b := g1.pathELength γ 0 t)
        (c := ENNReal.ofReal L) (ne_of_gt (by positivity))
        ENNReal.ofReal_ne_top uXd
    have hdist : g0.edist (γ 0) (γ t) ≤
        ENNReal.ofReal C * g1.pathELength γ 0 t := by
      exact (oK3 g0 aFm.contMDiffOn ht.1).trans
        liW
    have htri := ibY g0 p (γ 0) (γ t)
    rw [hγ0] at htri
    have hstrict : g0.edist p (γ t) < ENNReal.ofReal Q := by
      have hsum : g0.edist p x + g0.edist x (γ t) <
          ENNReal.ofReal q + ENNReal.ofReal (C * L) := by
        have hxd : g0.edist p x < ENNReal.ofReal q := hx
        have abf : g0.edist x (γ t) ≤
            ENNReal.ofReal C * g1.pathELength γ 0 t := by
          simpa [hγ0] using hdist
        have ibZ : ENNReal.ofReal C * g1.pathELength γ 0 t <
            ENNReal.ofReal (C * L) := by
          calc
            _ < ENNReal.ofReal C * ENNReal.ofReal L := abK
            _ = ENNReal.ofReal (C * L) := (ENNReal.ofReal_mul hC.le).symm
        have fMJ : g0.edist x (γ t) < ENNReal.ofReal (C * L) :=
          abf.trans_lt ibZ
        exact (ENNReal.add_lt_add_right (a := g0.edist x (γ t))
            (b := g0.edist p x) (c := ENNReal.ofReal q)
            (ne_top_of_lt fMJ) hxd).trans
          (ENNReal.add_lt_add_left (a := ENNReal.ofReal q)
            (b := g0.edist x (γ t)) (c := ENNReal.ofReal (C * L))
            ENNReal.ofReal_ne_top fMJ)
      have hadd : ENNReal.ofReal q + ENNReal.ofReal (C * L) =
          ENNReal.ofReal Q := by
        rw [← ENNReal.ofReal_add hq (mul_nonneg hC.le hL.le)]
      rw [hadd] at hsum
      exact htri.trans_lt hsum
    have hcont : Qq (fun s => g0.edist p (γ s)) :=
      (liV g0 p).comp aFm.continuous
    have hnhds : {s : ℝ | g0.edist p (γ s) < ENNReal.ofReal Q} ∈ 𝓝 t := by
      exact hcont.continuousAt (Iio_mem_nhds hstrict)
    exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hnhds) (by
      intro s hs
      change g0.edist p (γ s) < ENNReal.ofReal Q at hs
      exact hs.le)
  have liX : Icc (0 : ℝ) 1 ⊆ A := by
    apply cy4.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset a5e
    exact hstep
  have uXe : MapsTo γ (Icc (0 : ℝ) 1) (g0.ball p r) := by
    intro s hs
    have hsA : s ∈ A := liX hs
    change g0.edist p (γ s) < ENNReal.ofReal r
    exact hsA.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hQr)
  have liW := dxh g0 g1
    (C := C) hC.le hcomp γ uXe
  have abK :
      ENNReal.ofReal C * g1.pathELength γ 0 1 <
        ENNReal.ofReal C * ENNReal.ofReal L := by
    simpa [mul_comm] using ENNReal.mul_lt_mul_left
      (a := ENNReal.ofReal C) (b := g1.pathELength γ 0 1)
      (c := ENNReal.ofReal L) (ne_of_gt (by positivity))
      ENNReal.ofReal_ne_top caR
  have hdist : g0.edist (γ 0) (γ 1) ≤
      ENNReal.ofReal C * g1.pathELength γ 0 1 := by
    exact (oK3 g0 aFm.contMDiffOn zero_le_one).trans
      liW
  have htri := ibY g0 p (γ 0) (γ 1)
  rw [hγ0, hγ1] at htri
  have hsum : g0.edist p x + g0.edist x y <
      ENNReal.ofReal q + ENNReal.ofReal (C * L) := by
    have abf : g0.edist x y ≤
        ENNReal.ofReal C * g1.pathELength γ 0 1 := by
      simpa [hγ0, hγ1] using hdist
    have ibZ : ENNReal.ofReal C * g1.pathELength γ 0 1 <
        ENNReal.ofReal (C * L) := by
      calc
        _ < ENNReal.ofReal C * ENNReal.ofReal L := abK
        _ = ENNReal.ofReal (C * L) := (ENNReal.ofReal_mul hC.le).symm
    have fMJ : g0.edist x y < ENNReal.ofReal (C * L) :=
      abf.trans_lt ibZ
    have hxd : g0.edist p x < ENNReal.ofReal q := hx
    exact (ENNReal.add_lt_add_right (a := g0.edist x y)
        (b := g0.edist p x) (c := ENNReal.ofReal q)
        (ne_top_of_lt fMJ) hxd).trans
      (ENNReal.add_lt_add_left (a := ENNReal.ofReal q)
        (b := g0.edist x y) (c := ENNReal.ofReal (C * L))
        ENNReal.ofReal_ne_top fMJ)
  have hadd : ENNReal.ofReal q + ENNReal.ofReal (C * L) =
      ENNReal.ofReal Q := by
    rw [← ENNReal.ofReal_add hq (mul_nonneg hC.le hL.le)]
  rw [hadd] at hsum
  change g0.edist p y < ENNReal.ofReal Q
  exact htri.trans_lt hsum
theorem liU [T2Space M]
    {T K α r : ℝ} (F : bY n M (Icc 0 T))
    (hK : 0 < K) (hr : 0 < r) (hT0 : 0 ≤ T)
    (hT : T ≤ α / K) (p : M)
    (hcompact : Qm (closure ((F.metric 0).ball p r)))
    (hRm : ∀ t ∈ Icc 0 T, ∀ y ∈ (F.metric 0).ball p r,
      (F.connection t).iQ y ≤ K)
    (x : M) (hx : x ∈ (F.metric 0).ball p (r / 2)) :
    ∃ R : ℝ, 0 < R ∧ R < 3 * r / 4 ∧
      Qm {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} ∧
      {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} ⊆
        (F.metric 0).ball p (3 * r / 4) ∧
      ∀ t ∈ Icc 0 T,
        closure ((F.metric t).ball x (Real.exp (-(n : ℝ) * α) * r / 4)) ⊆
          {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} := by
  have hx' : (F.metric 0).edist p x < ENNReal.ofReal (r / 2) := hx
  have hd : ((F.metric 0).edist p x).toReal < r / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal hx'
  obtain ⟨q, hdq, hqr⟩ := exists_between hd
  have hq : 0 < q := (ENNReal.toReal_nonneg).trans_lt hdq
  have hxq : x ∈ (F.metric 0).ball p q := by
    change (F.metric 0).edist p x < ENNReal.ofReal q
    calc
      _ = ENNReal.ofReal ((F.metric 0).edist p x).toReal :=
        (ENNReal.ofReal_toReal (ne_top_of_lt hx')).symm
      _ < ENNReal.ofReal q := (ENNReal.ofReal_lt_ofReal_iff hq).2 hdq
  let R : ℝ := q + r / 4
  have aja : 0 < R := by dsimp [R]; linarith
  have dl9 : R < 3 * r / 4 := by dsimp [R]; linarith
  have hRr : R < r := by linarith
  have hclosed : IsClosed {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} :=
    isClosed_le (liV (F.metric 0) p) continuous_const
  have hsub : {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} ⊆
      (F.metric 0).ball p (3 * r / 4) := by
    intro y hy
    change (F.metric 0).edist p y < ENNReal.ofReal (3 * r / 4)
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 dl9)
  have uXf : {y | (F.metric 0).edist p y ≤ ENNReal.ofReal R} ⊆
      closure ((F.metric 0).ball p r) := by
    intro y hy
    apply subset_closure
    change (F.metric 0).edist p y < ENNReal.ofReal r
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hRr)
  refine ⟨R, aja, dl9, hcompact.of_isClosed_subset hclosed uXf, hsub, ?_⟩
  intro t ht
  have jg : Real.exp ((n : ℝ) * α) *
      (Real.exp (-(n : ℝ) * α) * r / 4) = r / 4 := by
    rw [mul_div_assoc, ← mul_assoc, ← Real.exp_add]
    simp
  have alI :
      (F.metric t).ball x (Real.exp (-(n : ℝ) * α) * r / 4) ⊆
        (F.metric 0).ball p R := by
    have h := uXa (F.metric 0) (F.metric t)
      p x hq.le (Real.exp_pos ((n : ℝ) * α))
      (by positivity : 0 < Real.exp (-(n : ℝ) * α) * r / 4)
      (show q + Real.exp ((n : ℝ) * α) *
          (Real.exp (-(n : ℝ) * α) * r / 4) < r by
        rw [jg]
        exact hRr)
      (fun y hy v => (uXg F hK hT0 hT p hRm
        ht hy v).1) hxq
    simpa only [jg, R] using h
  apply closure_minimal _ hclosed
  intro y hy
  have hy' := alI hy
  change (F.metric 0).edist p y < ENNReal.ofReal R at hy'
  exact hy'.le
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set Filter Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem uW1
    (g : RiemannianMetric n M) {x y : M} {L : ℝ≥0∞}
    (hxy : g.edist x y < L) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧ g.pathELength γ 0 1 < L := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hL, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hxy zero_lt_one
  exact ⟨γ, h0, h1, hγ, hL⟩
private theorem uW2
    (g h : RiemannianMetric n M) (p q : M) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hq : q ∈ g.ball p R)
    (hcomp : ∀ x ∈ g.ball p R, ∀ v : Qb (𝓡 n) x,
      h.cV x v ≤ C * g.cV x v) :
    h.edist p q ≤ ENNReal.ofReal C * g.edist p q := by
  have oK2 : g.edist p q ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_lt (show g.edist p q < ENNReal.ofReal R from hq)
  let d : ℝ := (g.edist p q).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R := ENNReal.toReal_lt_of_lt_ofReal hq
  have abf (ε : ℝ) (hε : 0 < ε) (hεR : d + ε < R) :
      h.edist p q ≤ ENNReal.ofReal (C * (d + ε)) := by
    have hlt : g.edist p q < ENNReal.ofReal (d + ε) := by
      calc
        g.edist p q = ENNReal.ofReal d := (ENNReal.ofReal_toReal oK2).symm
        _ < ENNReal.ofReal (d + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    obtain ⟨γ, hγ0, hγ1, aFm, caR⟩ :=
      uW1 g hlt
    have hmap : MapsTo γ (Icc 0 1) (g.ball p R) := by
      apply eKs g p (r := R) (a := 0) (b := 1)
        zero_le_one aFm.contMDiffOn hγ0
      exact caR.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hlen := dxh h g hC hcomp γ hmap
    have hed : h.edist (γ 0) (γ 1) ≤ h.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength
        aFm.contMDiffOn rfl rfl zero_le_one
    have hsum : h.edist p q ≤ ENNReal.ofReal C * ENNReal.ofReal (d + ε) := by
      calc
        h.edist p q ≤ h.pathELength γ 0 1 := by simpa [hγ0, hγ1] using hed
        _ ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := hlen
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (d + ε) :=
          mul_le_mul_of_nonneg_left caR.le zero_le
    simpa only [ENNReal.ofReal_mul hC] using hsum
  have hε : ∀ j : ℕ, 0 < (R - d) / 2 * (1 / ((j : ℝ) + 1)) := by
    intro j; positivity
  have hεR (j : ℕ) : d + (R - d) / 2 * (1 / ((j : ℝ) + 1)) < R := by
    have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    nlinarith [hdR]
  have hseq : ∀ j : ℕ,
      h.edist p q ≤ ENNReal.ofReal (C * (d + (R - d) / 2 *
        (1 / ((j : ℝ) + 1)))) := fun j => abf _ (hε j) (hεR j)
  have he : Tendsto (fun j : ℕ => (R - d) / 2 *
      (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (R - d) / 2)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hreal : Tendsto (fun j : ℕ => C *
      (d + (R - d) / 2 * (1 / ((j : ℝ) + 1)))) atTop (𝓝 (C * d)) :=
    by simpa only [add_zero] using ((he.const_add d).const_mul C)
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C *
      (d + (R - d) / 2 * (1 / ((j : ℝ) + 1))))) atTop
      (𝓝 (ENNReal.ofReal (C * d))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hlim' : Tendsto (fun j : ℕ => ENNReal.ofReal (C *
      (d + (R - d) / 2 * (1 / ((j : ℝ) + 1))))) atTop
      (𝓝 (ENNReal.ofReal C * g.edist p q)) := by
    simpa only [ENNReal.ofReal_mul hC, d, ENNReal.ofReal_toReal oK2] using hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall (hseq))
noncomputable def bmF
    (g : RiemannianMetric n M) (p : M) (R : ℝ) (x : M) : ℝ :=
  (min (g.edist p x) (ENNReal.ofReal R)).toReal
theorem liT {g : RiemannianMetric n M} {p x : M} {R : ℝ}
    (hR : 0 ≤ R) : bmF g p R x ≤ R := by
  unfold bmF
  have hcap : min (g.edist p x) (ENNReal.ofReal R) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
    (ENNReal.toReal_ofReal hR)
theorem gwD {g : RiemannianMetric n M}
    {p x : M} {R : ℝ} (hx : x ∈ g.ball p R) :
    bmF g p R x = (g.edist p x).toReal := by
  exact congrArg ENNReal.toReal (min_eq_left hx.le)
theorem ibX {g : RiemannianMetric n M}
    {p x : M} {R : ℝ} (hR : 0 ≤ R) (hx : ENNReal.ofReal R ≤ g.edist p x) :
    bmF g p R x = R := by
  simp only [bmF, min_eq_right hx, ENNReal.toReal_ofReal hR]
theorem liL [T2Space M]
    (g : RiemannianMetric n M) (p : M) (R : ℝ) :
    Qq (bmF g p R) := by
  let : Jd M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have hd : Qq (fun x => g.edist p x) := continuous_const.edist continuous_id
  have hm : Qq (fun x => min (g.edist p x) (ENNReal.ofReal R)) :=
    hd.min continuous_const
  apply continuous_iff_continuousAt.2
  intro x
  exact ENNReal.continuousAt_toReal (by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) |>.comp
      (hm.continuousAt)
theorem liP
    {T K R : ℝ} (F : bY n M (Icc 0 T)) (hK : 0 ≤ K) (hR : 0 < R)
    (p : M) {U : Set M}
    (alI : ∀ t ∈ Icc 0 T, (F.metric t).ball p R ⊆ U)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      (F.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : M) :
    bmF (F.metric s) p R x ≤
      Real.exp ((n : ℝ) * K * |s - t|) * bmF (F.metric t) p R x := by
  have hnorm (y : M) (hy : y ∈ U) (v : Qb (𝓡 n) y) :
      (F.metric s).cV y v ≤
        Real.exp ((n : ℝ) * K * |s - t|) * (F.metric t).cV y v := by
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
      have h := (tangentNorm_comparison_at_of_curvature_bound F hs ht hst hK y
        (fun τ hτ => hRm τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩ y hy) v).1
      have hm := mul_le_mul_of_nonneg_left h
        (Real.exp_pos ((n : ℝ) * K * (t - s))).le
      have he : Real.exp ((n : ℝ) * K * (t - s)) *
          Real.exp (-(n : ℝ) * K * (t - s)) = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1; congr 1; ring
      rwa [← mul_assoc, he, one_mul] at hm
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact (tangentNorm_comparison_at_of_curvature_bound F ht hs hts hK y
        (fun τ hτ => hRm τ ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩ y hy) v).2
  have he0 : 0 ≤ Real.exp ((n : ℝ) * K * |s - t|) := (Real.exp_pos _).le
  have he1 : 1 ≤ Real.exp ((n : ℝ) * K * |s - t|) := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK) (abs_nonneg _)
  by_cases hx : x ∈ (F.metric t).ball p R
  · have hd := uW2 (F.metric t) (F.metric s) p x hR he0 hx
      (fun y hy v => hnorm y (alI t ht hy) v)
    have hfin : (F.metric t).edist p x ≠ (⊤ : ℝ≥0∞) := ne_top_of_lt hx
    have hc := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      ((min_le_left ((F.metric s).edist p x) (ENNReal.ofReal R)).trans hd)
    rw [gwD hx]
    simpa only [bmF, ENNReal.toReal_mul, ENNReal.toReal_ofReal he0] using hc
  · have hx' : ENNReal.ofReal R ≤ (F.metric t).edist p x :=
      le_of_not_gt hx
    rw [ibX hR.le hx']
    exact (liT hR.le).trans (by nlinarith)
theorem uW3
    {T K R : ℝ} (F : bY n M (Icc 0 T)) (hK : 0 ≤ K) (hR : 0 < R)
    (p : M) {U : Set M}
    (alI : ∀ t ∈ Icc 0 T, (F.metric t).ball p R ⊆ U)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      (F.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : M) :
    |bmF (F.metric s) p R x - bmF (F.metric t) p R x| ≤
      (Real.exp ((n : ℝ) * K * |s - t|) - 1) * R := by
  have hst := liP F hK hR p alI hRm hs ht x
  have hts := liP F hK hR p alI hRm ht hs x
  rw [abs_sub_comm t s] at hts
  have he : 0 ≤ Real.exp ((n : ℝ) * K * |s - t|) - 1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK) (abs_nonneg _))
  have hb := mul_le_mul_of_nonneg_left
    (liT (g := F.metric t) (p := p) (x := x) hR.le) he
  have ha := mul_le_mul_of_nonneg_left
    (liT (g := F.metric s) (p := p) (x := x) hR.le) he
  exact abs_le.mpr ⟨by nlinarith only [hts, ha], by nlinarith only [hst, hb]⟩
theorem liM [T2Space M]
    {T K R : ℝ} (F : bY n M (Icc 0 T)) (hK : 0 ≤ K) (hR : 0 < R)
    (p : M) {U : Set M}
    (alI : ∀ t ∈ Icc 0 T, (F.metric t).ball p R ⊆ U)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      (F.connection t).iQ x ≤ K) :
    Qr (fun z : ℝ × M => bmF (F.metric z.1) p R z.2)
      (Icc 0 T ×ˢ (univ : Set M)) := by
  intro z hz
  change Tendsto _ (𝓝[Icc 0 T ×ˢ (univ : Set M)] z) (𝓝 _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have htime : Qq (fun w : ℝ × M =>
      (Real.exp ((n : ℝ) * K * |w.1 - z.1|) - 1) * R) := by fun_prop
  have oD : Qq (fun w : ℝ × M =>
      |bmF (F.metric z.1) p R w.2 -
        bmF (F.metric z.1) p R z.2|) :=
    ((liL (F.metric z.1) p R).comp continuous_snd
      |>.sub continuous_const).abs
  have hlim : Tendsto (fun w : ℝ × M =>
      (Real.exp ((n : ℝ) * K * |w.1 - z.1|) - 1) * R +
        |bmF (F.metric z.1) p R w.2 -
          bmF (F.metric z.1) p R z.2|)
      (𝓝[Icc 0 T ×ˢ (univ : Set M)] z) (𝓝 0) := by
    convert ((htime.add oD).continuousAt (x := z)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Icc 0 T ×ˢ (univ : Set M))) using 1 <;>
      ext w <;> simp
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  calc
    dist (bmF (F.metric w.1) p R w.2)
        (bmF (F.metric z.1) p R z.2) ≤
      dist (bmF (F.metric w.1) p R w.2)
          (bmF (F.metric z.1) p R w.2) +
        dist (bmF (F.metric z.1) p R w.2)
          (bmF (F.metric z.1) p R z.2) := dist_triangle _ _ _
    _ ≤ _ := by
      simp only [Real.dist_eq]
      exact add_le_add
        (uW3 F hK hR p alI hRm hw.1 hz.1 w.2) le_rfl
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "End" => V →L[ℝ] V
private theorem uV6
    {X Y : Type*} [Qh X] [Qs ℝ X]
    [Qh Y] [Qs ℝ Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} {f' : X} {s : Set ℝ} {t : ℝ}
    (hf : Qo f f' s t) :
    Qo (fun a => L (f a)) (L f') s t :=
  HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := X) (E := Y)
    (l := L) (f := f) t L.hasFDerivAt hf
private theorem uV7
    {X : Type*} [Qh X] [Qs ℝ X]
    {f : ℝ → X} {f' : X} {s : Set ℝ} {t : ℝ}
    (hf : Qo f f' s t) :
    Qo (fun a => -f a) (-f') s t :=
  hf.neg
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uV8
    {G : ℝ → V →L[ℝ] V →L[ℝ] V} {A : ℝ → V →L[ℝ] V}
    {H : V →L[ℝ] V →L[ℝ] V} {J : V →L[ℝ] V} {s : Set ℝ} {t : ℝ}
    (hG : Qo G H s t) (hA : Qo A J s t) :
    Qo (fun a => -(G a).bilinearComp (A a) (A a))
      (-H.bilinearComp (A t) (A t) - (G t).bilinearComp J (A t) -
        (G t).bilinearComp (A t) J) s t := by
  let L :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V V).toLinearIsometry.toContinuousLinearMap
  have aCw {f : ℝ → V →L[ℝ] V →L[ℝ] V} {f' : V →L[ℝ] V →L[ℝ] V}
      (hf : Qo f f' s t) :
      Qo (fun a => (f a).flip) f'.flip s t := by
    have hh := uV6
      (X := V →L[ℝ] V →L[ℝ] V) (Y := V →L[ℝ] V →L[ℝ] V) L hf
    simpa +instances only [L, ContinuousLinearMap.coe_flipₗᵢ] using! hh
  have h := aCw ((aCw (hG.clm_comp hA)).clm_comp hA)
  have hneg : Qo
      (fun a => -(((G a).comp (A a)).flip.comp (A a)).flip)
      (-(((H.comp (A t) + (G t).comp J).flip.comp (A t) +
        ((G t).comp (A t)).flip.comp J).flip)) s t := by
    exact uV7 (X := V →L[ℝ] V →L[ℝ] V) h
  have hfun : (fun a => -(((G a).comp (A a)).flip.comp (A a)).flip) =
      (fun a => -(G a).bilinearComp (A a) (A a)) := rfl
  have heq : -(((H.comp (A t) + (G t).comp J).flip.comp (A t) +
      ((G t).comp (A t)).flip.comp J).flip) =
      -H.bilinearComp (A t) (A t) - (G t).bilinearComp J (A t) -
        (G t).bilinearComp (A t) J := by
    ext v w : 2
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.bilinearComp_apply, add_apply, sub_apply, neg_apply]
    abel
  rw [hfun, heq] at hneg
  exact hneg
theorem uV9
    (N : ℕ) (τ : ℕ → ℝ) (f : ℝ → ℝ)
    (hN : 0 < N)
    (hstep : ∀ i, i < N → τ i < τ (i + 1))
    (hzero : τ 0 = 0) (hone : τ N = 1)
    (hτ : ∀ i, i ≤ N → 0 ≤ τ i ∧ τ i ≤ 1)
    (hf : Qr f (Icc (0 : ℝ) 1)) :
    (∑ i ∈ Finset.range N, ∫ t in τ i..τ (i + 1), f t) =
      ∫ t in (0 : ℝ)..1, f t := by
  have ahM (i : ℕ) (hi : i < N) :
      IntervalIntegrable f volume (τ i) (τ (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hstep i hi).le
    apply hf.mono
    intro t ht
    have hbounds := hτ i (Nat.le_of_lt hi)
    have ibR := hτ (i + 1) (Nat.succ_le_of_lt hi)
    exact ⟨hbounds.1.trans ht.1, ht.2.trans ibR.2⟩
  rw [intervalIntegral.sum_integral_adjacent_intervals ahM, hzero, hone]
set_option backward.isDefEq.respectTransparency false in
theorem uWa
    (g : RiemannianMetric n M) {c : Qf M V}
    (hc : Qn (𝓡 n) 𝓘(ℝ, V) ∞ c c.source)
    (hi : Qn 𝓘(ℝ, V) (𝓡 n) ∞ c.symm c.target)
    {a b : ℝ} (hab : a < b) (F : ℝ → V → V) (z : V)
    (hF : Qk ℝ 1 (fun t => F t z) (Icc a b))
    (daR : ∀ t, t ∈ Icc a b → F t z ∈ c.target) :
    fMB g (fun t => c.symm (F t z)) a b =
      ∫ t in a..b, aIf g c (F t z)
        (derivWithin (fun s => F s z) (Icc a b) t)
        (derivWithin (fun s => F s z) (Icc a b) t) := by
  unfold fMB
  apply intervalIntegral.integral_congr
  intro t ht'
  have ht : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht'
  have hFD : DifferentiableWithinAt ℝ (fun s => F s z) (Icc a b) t :=
    hF.differentiableOn (by norm_num) t ht
  have hFM : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
      (fun s => F s z) (Icc a b) t := hFD.mdifferentiableWithinAt
  have hcg : Qz 𝓘(ℝ, V) (𝓡 n) c.symm (F t z) :=
    (hi.contMDiffAt (c.open_target.mem_nhds (daR t ht))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin t
    (f := fun s => F s z) (g := c.symm) (s := Icc a b)
    hcg hFM ((uniqueDiffOn_Icc hab).uniqueMDiffOn t ht)
  have abx :
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n)
          (c.symm ∘ (fun s => F s z)) (Icc a b) t 1 =
        mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (F t z)
          (derivWithin (fun s => F s z) (Icc a b) t) := by
    have hcomp' := congrArg (fun L => L (1 : ℝ)) hcomp
    change _ = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (F t z)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s => F s z) (Icc a b) t 1) at hcomp'
    simpa +instances only [mfderivWithin_eq_fderivWithin, derivWithin, Function.comp_def]
      using! hcomp'
  change g.inner (c.symm (F t z))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n)
        (c.symm ∘ (fun s => F s z)) (Icc a b) t 1)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n)
        (c.symm ∘ (fun s => F s z)) (Icc a b) t 1) = _
  rw [abx]
  rfl
theorem uWb
    (D : aO g) {c : Qf M V}
    (hc : Qn (𝓡 n) 𝓘(ℝ, V) ∞ c c.source)
    (hi : Qn 𝓘(ℝ, V) (𝓡 n) ∞ c.symm c.target)
    {a b : ℝ} (hab : a < b) (x : ℝ → V) (P : ℝ → End)
    (left right : V → V) (z : V)
    (hF : Qk ℝ 1
      (fun t => daQ a b x
        (fun s => s • P s)
        (fun s => -(axl D c (x s)).bilinearComp
          (s • P s) (s • P s)) left right t z) (Icc a b))
    (daR : ∀ t, t ∈ Icc a b →
      daQ a b x
        (fun s => s • P s)
        (fun s => -(axl D c (x s)).bilinearComp
          (s • P s) (s • P s)) left right t z ∈ c.target) :
    ∫ t in a..b, d7x D c a b x P left right t z =
      fMB g
        (fun t => c.symm (daQ a b x
          (fun s => s • P s)
          (fun s => -(axl D c (x s)).bilinearComp
            (s • P s) (s • P s)) left right t z)) a b := by
  let F : ℝ → V → V := daQ a b x
    (fun s => s • P s)
    (fun s => -(axl D c (x s)).bilinearComp
      (s • P s) (s • P s)) left right
  have h := uWa g hc hi hab F z hF daR
  simpa only [d7x, F] using h.symm
theorem uWc
    {m N : ℕ} (D : aO g)
    (c : Fin m → Qf M (Qa ℝ (Fin n)))
    (cstar : Qf M (Qa ℝ (Fin n)))
    (label : Fin N → Fin m) (γ : ℝ → M)
    (P : Fin N → ℝ →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) (j : Fin N)
    (t : ℝ) (z : Qa ℝ (Fin n))
    (hpos :
      cHX D c cstar label γ P j t z =
        dQO D (c (label j))
          (aLU c cstar label j.castSucc)
          (aLU c cstar label j.succ)
          (ant N j.val) (ant N (j.val + 1))
          (bSR c cstar label γ P j t) z)
    (abx :
      derivWithin
          (fun s => cHX D c cstar label γ P j s z)
          (Icc (ant N j.val) (ant N (j.val + 1))) t =
        dQP D (c (label j))
          (aLU c cstar label j.castSucc)
          (aLU c cstar label j.succ)
          (ant N j.val) (ant N (j.val + 1))
          (bSR c cstar label γ P j t) z) :
      clS g D (c (label j))
          (aLU c cstar label j.castSucc)
          (aLU c cstar label j.succ)
          (ant N j.val) (ant N (j.val + 1))
          (bSR c cstar label γ P j t) z =
        d7x D (c (label j))
          (ant N j.val) (ant N (j.val + 1))
          ((c (label j)) ∘ γ) (P j)
          (b0Z D c cstar label γ P j j.castSucc)
          (b0Z D c cstar label γ P j j.succ) t z := by
  simp only [clS, d7x]
  change aIf g (c (label j))
      (dQO D (c (label j))
        (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))
        (bSR c cstar label γ P j t) z)
      (dQP D (c (label j))
        (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))
        (bSR c cstar label γ P j t) z)
      (dQP D (c (label j))
        (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))
        (bSR c cstar label γ P j t) z) =
    aIf g (c (label j))
      (cHX D c cstar label γ P j t z)
      (derivWithin (fun s => cHX D c cstar label γ P j s z)
        (Icc (ant N j.val) (ant N (j.val + 1))) t)
      (derivWithin (fun s => cHX D c cstar label γ P j s z)
        (Icc (ant N j.val) (ant N (j.val + 1))) t)
  rw [hpos, abx]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uWd
    [T2Space M] {m N : ℕ} (D : aO g)
    (hN : 0 < N) (c : Fin m → Qf M V)
    (cstar : Qf M V) (label : Fin N → Fin m)
    (γ : ℝ → M) (P : Fin N → ℝ → End)
    (hc : ∀ i, Qn (𝓡 n) 𝓘(ℝ, V) ∞ (c i) (c i).source)
    (hi : ∀ i, Qn 𝓘(ℝ, V) (𝓡 n) ∞ (c i).symm (c i).target)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : ∀ j : Fin N, MapsTo γ
      (Icc (ant N j.val) (ant N (j.val + 1))) (c (label j)).source)
    (hPd : ∀ j t, t ∈ Icc (ant N j.val) (ant N (j.val + 1)) →
      Qo (P j)
        (-((axl D (c (label j)) (c (label j) (γ t))
          (deriv ((c (label j)) ∘ γ) t)).comp (P j t)))
        (Icc (ant N j.val) (ant N (j.val + 1))) t)
    (hq : γ 1 ∈ cstar.source)
    (hPL : ∀ j : Fin N, P j (ant N j.val) =
      (fderiv ℝ ((c (label j)) ∘
        (aLU c cstar label j.castSucc).symm)
        (cAp c cstar label γ j.castSucc)).comp
        (b02 P j.castSucc))
    (hPR : ∀ j : Fin N, P j (ant N (j.val + 1)) =
      (fderiv ℝ ((c (label j)) ∘
        (aLU c cstar label j.succ).symm)
        (cAp c cstar label γ j.succ)).comp
        (b02 P j.succ))
    (j : Fin N) (t : ℝ)
    (ht : t ∈ Icc (ant N j.val) (ant N (j.val + 1)))
    (z : V) :
    clS g D (c (label j))
        (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ)
        (ant N j.val) (ant N (j.val + 1))
        (bSR c cstar label γ P j t) z =
      d7x D (c (label j))
        (ant N j.val) (ant N (j.val + 1))
        ((c (label j)) ∘ γ) (P j)
        (b0Z D c cstar label γ P j j.castSucc)
        (b0Z D c cstar label γ P j j.succ) t z := by
  let a : ℝ := ant N j.val
  let b : ℝ := ant N (j.val + 1)
  let x : ℝ → V := (c (label j)) ∘ γ
  let Γ : V → V →L[ℝ] V →L[ℝ] V := axl D (c (label j))
  let A : ℝ → End := fun s => s • P j s
  let T : V := deriv (x) t
  let J : End := P j t - (Γ (x t) T).comp (A t)
  let H := fderiv ℝ Γ (x t) T
  let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun s =>
    -(Γ (x s)).bilinearComp (A s) (A s)
  let B1 := -H.bilinearComp (A t) (A t) -
    (Γ (x t)).bilinearComp J (A t) -
    (Γ (x t)).bilinearComp (A t) J
  have hab : a < b := by
    exact dBd hN j.val
  have jU := jzb (hc (label j)) hγ hab
    (lU j)
  have uWe : Qo x
      (derivWithin x (Icc a b) t) (Icc a b) t := by
    exact ((jU.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
  have hxd : Qo x T (Icc a b) t := by
    apply uWe.congr_deriv
    simpa only [x, Function.comp_apply] using jU.2.2 t ht
  have hA : Qo A J (Icc a b) t := by
    have h := (hasDerivWithinAt_id t (Icc a b)).smul (hPd j t ht)
    apply h.congr_deriv
    ext v : 1
    simp only [A, J, Γ, T, x, id_eq, one_smul, add_apply, sub_apply, neg_apply,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_neg,
      Function.comp_apply]
    abel_nf
  have hxt : x t ∈ (c (label j)).target :=
    (c (label j)).map_source (lU j ht)
  have hΓ : DifferentiableAt ℝ Γ (x t) :=
    ((d5L D (hc (label j)) (hi (label j))).contDiffAt
      ((c (label j)).open_target.mem_nhds hxt)).differentiableAt (by simp)
  have hG : Qo (fun s => Γ (x s)) H (Icc a b) t :=
    HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
      (F := V) (E := V →L[ℝ] V →L[ℝ] V) (l := Γ) (f := x) t
      hΓ.hasFDerivAt hxd
  have hB : Qo B B1 (Icc a b) t :=
    uV8 hG hA
  have hInv (k : Fin (N + 1)) : (aLU c cstar label k).symm
      (cAp c cstar label γ k) = γ (ant N k.val) :=
    (aLU c cstar label k).left_inv
      (liB hN c cstar label γ lU hq k)
  have z8 (s : ℝ) : bdM (x s) (A s) (B s) z =
      ctl D (c (label j)) s (c (label j) (γ s)) (P j s) z := by
    simp only [bdM, ctl, x, A, B, Γ,
      Function.comp_apply, neg_apply, ContinuousLinearMap.bilinearComp_apply,
      smul_apply, smul_neg, sub_eq_add_neg]
  have hleft : dQQ D (c (label j))
      (aLU c cstar label j.castSucc) a
      (cAp c cstar label γ j.castSucc)
      (b02 P j.castSucc) z =
        b0Z D c cstar label γ P j j.castSucc z -
          bdM (x a) (A a) (B a) z := by
    rw [z8 a]
    simp only [dQQ, ibS, ibT,
      b0Z, dBe, Function.comp_apply, hInv, Fin.val_castSucc,
      ← hPL j, a]
  have hright : dQQ D (c (label j))
      (aLU c cstar label j.succ) b
      (cAp c cstar label γ j.succ)
      (b02 P j.succ) z =
        b0Z D c cstar label γ P j j.succ z -
          bdM (x b) (A b) (B b) z := by
    rw [z8 b]
    simp only [dQQ, ibS, ibT,
      b0Z, dBe, Function.comp_apply, hInv, Fin.val_succ,
      ← hPR j, b]
  have em0 := (oKL a b t z x A B
    (b0Z D c cstar label γ P j j.castSucc)
    (b0Z D c cstar label γ P j j.succ)
    T J B1 hxd hA hB).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
  have abx : derivWithin
      (fun s => cHX D c cstar label γ P j s z)
      (Icc (ant N j.val) (ant N (j.val + 1))) t =
      dQP D (c (label j))
        (aLU c cstar label j.castSucc)
        (aLU c cstar label j.succ) a b
        (bSR c cstar label γ P j t) z := by
    have oA :
        dQP D (c (label j))
          (aLU c cstar label j.castSucc)
          (aLU c cstar label j.succ) a b
          (bSR c cstar label γ P j t) z =
        T + J z + (1 / 2 : ℝ) • B1 z z + (b - a)⁻¹ •
          ((b0Z D c cstar label γ P j j.succ z -
            bdM (x b) (A b) (B b) z) -
           (b0Z D c cstar label γ P j j.castSucc z -
            bdM (x a) (A a) (B a) z)) := by
      simp only [dQP, bSR, dBf, d7y, dBg,
        d7z, hleft, hright, dQR, daS, esg, esh,
        fMC, ibV, A, B1, H, J, T, x, Γ, Function.comp_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        sub_apply, neg_apply, smul_apply, smul_add, smul_sub, smul_neg]
      abel
    simpa only [cHX, a, b, x, A, B, Γ, Function.comp_apply]
      using Eq.trans em0 oA.symm
  have hpos := oKM D hN c cstar label γ P
    lU hq j (hPL j) (hPR j) t z
  exact uWc D c cstar label γ P j t z
    hpos abx
theorem uWf
    (D : aO g) {c : Qf M V}
    {a b : ℝ} (hab : a < b) (x : ℝ → V)
    (P : ℝ → End) (left right : V → V)
    (hl0 : left 0 = x a) (hr0 : right 0 = x b)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hderiv : derivWithin x (Icc a b) t = deriv x t) :
    d7x D c a b x P left right t 0 =
      aIf g c (x t) (deriv x t) (deriv x t) := by
  let A : ℝ → End := fun s => s • P s
  let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun s =>
    -(axl D c (x s)).bilinearComp (A s) (A s)
  let F := daQ a b x A B left right
  have hF (s : ℝ) : F s 0 = x s := by
    simp only [F, daQ, bdM, map_zero,
      smul_zero, add_zero, hl0, hr0, sub_self]
  have hW : derivWithin (fun s => F s 0) (Icc a b) t = deriv x t := by
    rw [show (fun s => F s 0) = x by funext s; exact hF s, hderiv]
  change aIf g c (F t 0)
    (derivWithin (fun s => F s 0) (Icc a b) t)
    (derivWithin (fun s => F s 0) (Icc a b) t) = _
  rw [hF t, hW]
theorem uWg
    (D : aO g) {c : Qf M V}
    {a b : ℝ} (hab : a < b) (γ : ℝ → M)
    (P : ℝ → End) (left right : V → V)
    (hc : Qn (𝓡 n) 𝓘(ℝ, V) ∞ c c.source)
    (hi : Qn 𝓘(ℝ, V) (𝓡 n) ∞ c.symm c.target)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : MapsTo γ (Icc a b) c.source)
    (hl0 : left 0 = (c ∘ γ) a) (hr0 : right 0 = (c ∘ γ) b)
    (t : ℝ) (ht : t ∈ Icc a b) :
    d7x D c a b (c ∘ γ) P left right t 0 =
      (aPt g γ t) ^ 2 := by
  have jU := jzb hc hγ hab lU
  have hzero := uWf (c := c) D hab
    (c ∘ γ) P left right hl0 hr0 t ht (jU.2.2 t ht)
  have d7 := oKN (g := g) hc hi hγ
    (lU ht)
  have hnonneg : 0 ≤ aIf g c ((c ∘ γ) t)
      (deriv (c ∘ γ) t) (deriv (c ∘ γ) t) := by
    by_cases hv : deriv (c ∘ γ) t = 0
    · simp [hv]
    · exact (jt2 g hc hi (c.map_source (lU ht)) hv).le
  calc
    d7x D c a b (c ∘ γ) P left right t 0 =
        aIf g c ((c ∘ γ) t)
          (deriv (c ∘ γ) t) (deriv (c ∘ γ) t) := hzero
    _ = (Real.sqrt (aIf g c ((c ∘ γ) t)
          (deriv (c ∘ γ) t) (deriv (c ∘ γ) t))) ^ 2 :=
      (Real.sq_sqrt hnonneg).symm
    _ = (aPt g γ t) ^ 2 := by
      simpa only [Function.comp_apply] using congrArg (fun r : ℝ => r ^ 2) d7.2
theorem uWh
    [T2Space M] (g : RiemannianMetric n M) (D : aO g)
    (p q : M) (cstar : Qf M (Qa ℝ (Fin n)))
    (J : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) q)
    (σ : Fin n ≃ Fin (Module.finrank ℝ (Qb (𝓡 n) q)))
    (hq : q ∈ cstar.source) (h0 : cstar q = 0)
    (hc : Qn (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      cstar cstar.source)
    (hi : Qn 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞
      cstar.symm cstar.target)
    (hJ : ∀ i, J (EuclideanSpace.basisFun (Fin n) ℝ i) =
      g.orthonormalBasis q (σ i))
    (hd : mvfderiv (𝓡 n) cstar q =
      (J.symm : Qb (𝓡 n) q →L[ℝ] Qa ℝ (Fin n)))
    (hH : ∀ i a b, D.k8 (fun y => cstar y i) q a b = 0)
    (r : ℝ) (hr : 0 < r) (P : Qa ℝ (Fin n) → ℝ)
    (hP : Qy ℝ ∞ P) (hP0 : P 0 = (g.edist p q).toReal)
    (hfinite : ∀ z, ‖z‖ < r →
      g.edist p (cstar.symm z) ≠ (⊤ : ℝ≥0∞))
    (arJ : ∀ z, ‖z‖ < r →
      (g.edist p (cstar.symm z)).toReal ≤ P z)
    (oR : ‖fderiv ℝ P 0‖ ≤ 1)
    (K ε : ℝ)
    (htrace : (∑ i : Fin n, fderiv ℝ (fderiv ℝ P) 0
      (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i)) ≤
      (n : ℝ) / (g.edist p q).toReal +
        (n : ℝ) * K * (g.edist p q).toReal + ε) :
    ∃ (U : Set M) (u : M → ℝ),
      IsOpen U ∧ q ∈ U ∧
      Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U ∧
      u q = (g.edist p q).toReal ∧
      (∀ y ∈ U, g.edist p y ≤ ENNReal.ofReal (u y)) ∧
      aOX g u q ≤ 1 ∧
      D.laplacian u q ≤
        (n : ℝ) / (g.edist p q).toReal +
          (n : ℝ) * K * (g.edist p q).toReal + ε := by
  let U : Set M := cstar.source ∩ cstar ⁻¹' Metric.ball (0 : Qa ℝ (Fin n)) r
  let u : M → ℝ := P ∘ cstar
  have hU : IsOpen U :=
    hc.continuousOn.isOpen_inter_preimage cstar.open_source Metric.isOpen_ball
  have hqU : q ∈ U := by
    refine ⟨hq, ?_⟩
    change cstar q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    rw [h0]
    exact Metric.mem_ball_self hr
  have hu : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U := by
    dsimp only [u]
    exact (hP.contMDiff.comp_contMDiffOn hc).mono inter_subset_left
  have huq : u q = (g.edist p q).toReal := by
    simpa only [u, Function.comp_apply, h0] using hP0
  have hdist : ∀ y ∈ U, g.edist p y ≤ ENNReal.ofReal (u y) := by
    intro y hy
    have hz : ‖cstar y‖ < r := by
      have hy2 : cstar y ∈ Metric.ball (0 : Qa ℝ (Fin n)) r := hy.2
      simpa only [Metric.mem_ball, dist_zero_right] using hy2
    have uWi := hfinite (cstar y) hz
    have uWj : g.edist p y ≠ (⊤ : ℝ≥0∞) := by
      simpa only [cstar.left_inv hy.1] using uWi
    have glR := arJ (cstar y) hz
    rw [cstar.left_inv hy.1] at glR
    have hto : ENNReal.ofReal ((g.edist p y).toReal) = g.edist p y :=
      ENNReal.ofReal_toReal uWj
    calc
      g.edist p y = ENNReal.ofReal ((g.edist p y).toReal) := hto.symm
      _ ≤ ENNReal.ofReal (P (cstar y)) := ENNReal.ofReal_le_ofReal glR
      _ = ENNReal.ofReal (u y) := by rfl
  have hop := uWk D hc hi hq h0 J σ hJ hd hH hP
  have ckC : aOX g u q ≤ 1 := by
    rw [hop.1]
    nlinarith [norm_nonneg (fderiv ℝ P 0)]
  have e9m : D.laplacian u q ≤
      (n : ℝ) / (g.edist p q).toReal +
        (n : ℝ) * K * (g.edist p q).toReal + ε := by
    simpa only [u, hop.2] using htrace
  exact ⟨U, u, hU, hqU, hu, huq, hdist, ckC, e9m⟩
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem liC [T2Space M]
    (D : aO g) (p q : M) (R K : ℝ)
    (hcompact : Qm (closure (g.ball p R))) (hq : q ∈ g.ball p R)
    (hd : 0 < (g.edist p q).toReal) (hK : 0 ≤ K)
    (hRm : ∀ y ∈ g.ball p R, D.iQ y ≤ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set M) (u : M → ℝ), IsOpen U ∧ q ∈ U ∧
      Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U ∧ u q = (g.edist p q).toReal ∧
      (∀ y ∈ U, g.edist p y ≤ ENNReal.ofReal (u y)) ∧
      aOX g u q ≤ 1 ∧ D.laplacian u q ≤
        (n : ℝ) / (g.edist p q).toReal +
          (n : ℝ) * K * (g.edist p q).toReal + ε := by
  classical
  let d := (g.edist p q).toReal
  have hfin : g.edist p q ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt (hq.trans ENNReal.ofReal_lt_top)
  have hdR : d < R := ENNReal.toReal_lt_of_lt_ofReal hq
  have hR : 0 < R := hd.trans hdR
  obtain ⟨m, c, C, r₀, L, B₀, hr₀, _hr₀1, hL, hB₀, hc, hi, hC,
    hCs, _himage, _hcover, adr, d7, ahj⟩ :=
    uWl D hcompact
  obtain ⟨cstar, J, σ, dl8, liD, ab8, ctm, hJ, gqa, hJd, hH⟩ :=
    uWm D q
  obtain ⟨N, hN, _hmesh, _hshort, hframes⟩ :=
    uWn D c C hc hi hCs hr₀ hL hB₀
      hR.le adr d7 ahj
  let a : Fin N → ℝ := fun i => ant N i.val
  let b : Fin N → ℝ := fun i => ant N (i.val + 1)
  have hab (i : Fin N) : a i < b i := dBd hN i.val
  have b43 : 0 < (N : ℝ) := by exact_mod_cast hN
  have htime (k : ℕ) (hk : k ≤ N) :
      0 ≤ ant N k ∧ ant N k ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) b43.le
    · exact (div_le_one b43).mpr (by exact_mod_cast hk)
  have ha (i : Fin N) : 0 ≤ a i := (htime i.val i.isLt.le).1
  have hb (i : Fin N) : b i ≤ 1 := (htime (i.val + 1) (Nat.succ_le_of_lt i.isLt)).2
  have hsize : ∑ i, (b i - a i) = 1 := by
    have he (i : Fin N) : b i - a i = 1 / (N : ℝ) := by
      simp only [a, b, ant, Nat.cast_add, Nat.cast_one]
      ring
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt b43]
  let ce := c0B c cstar
  let Ce := fMD C q
  have hex (k : Sum (Fin m) Unit) :=
    oKO c cstar C q hC hCs hc hi dl8 ab8 ctm k
  obtain ⟨ρ, B, hρ, _hρ1, hB, huniform⟩ :=
    uWo D ce Ce (fun k => (hex k).2.2.1)
      (fun k => (hex k).2.2.2) (fun k => (hex k).1) (fun k => (hex k).2.1)
      a b hab L R hL hR.le
  obtain ⟨γ, hγ, bKQ, oM, zQ, hlim⟩ :=
    liE g hfin hdR
  have yP (j : ℕ) :
      ∃ Jj : V ≃L[ℝ] Qb (𝓡 n) (γ j 1),
        (∀ v w, g.inner (γ j 1) (Jj v) (Jj w) = inner ℝ v w) ∧
        mvfderiv (𝓡 n) cstar (γ j 1) =
          (Jj.symm : Qb (𝓡 n) (γ j 1) →L[ℝ] V) := by
    rw [(hγ j).2.1]
    exact ⟨J, gqa, hJd⟩
  choose Jj hJj hdj using yP
  have hframe (j : ℕ) := hframes (γ j) (hγ j).2.2
    (fun t ht => subset_closure (bKQ j ht)) (oM j)
    (Jj j : V →L[ℝ] Qb (𝓡 n) (γ j 1)) (hJj j)
  choose label P oKP hPC hPd hjoin j6 hpair hPn hT _hA using hframe
  have lU (j : ℕ) (i : Fin N) : MapsTo (γ j) (Icc (a i) (b i))
      (c (label j i)).source :=
    fun t ht => hCs (label j i) (interior_subset (oKP j i ht))
  have hqj (j : ℕ) : γ j 1 ∈ cstar.source := by rw [(hγ j).2.1]; exact dl8
  have fMF (j : ℕ) (i : Fin N) := oKQ D hN c cstar
    (label j) (γ j) (P j) hc hi (lU j) ab8 ctm (hqj j) (Jj j) (hdj j)
    (hjoin j) (j6 j) i i.castSucc (Or.inl rfl)
  have fMG (j : ℕ) (i : Fin N) := oKQ D hN c cstar
    (label j) (γ j) (P j) hc hi (lU j) ab8 ctm (hqj j) (Jj j) (hdj j)
    (hjoin j) (j6 j) i i.succ (Or.inr rfl)
  have aWX (j : ℕ) (i : Fin N) := uWp hN c cstar C
    hC hCs hc hi q dl8 ab8 ctm (label j) (γ j) (P j) (hγ j).2.2
    (hγ j).2.1 (oKP j) (hPC j) hL (hPn j) (hT j) i
  have hmem (j : ℕ) (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      bSR c cstar (label j) (γ j) (P j) i t ∈
        liG ce Ce (a i) (b i) L R (Sum.inl (label j i))
          (cf4 (label j) i.castSucc)
          (cf4 (label j) i.succ) :=
    (aWX j i).2.2.2.2.2.2.2 ht
  have hdom (j : ℕ) (i : Fin N) (z : V) (hz : ‖z‖ < ρ)
      (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (bSR c cstar (label j) (γ j) (P j) i t, z) ∈
        dnc D (c (label j i))
          (aLU c cstar (label j) i.castSucc)
          (aLU c cstar (label j) i.succ) (a i) (b i) :=
    (huniform i (Sum.inl (label j i)) (cf4 (label j) i.castSucc)
      (cf4 (label j) i.succ)).1
      ⟨hmem j i t ht, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le⟩
  let e : ℕ → Fin N → ℝ → V → ℝ := fun j i => d7x D
    (c (label j i)) (a i) (b i) ((c (label j i)) ∘ γ j) (P j i)
    (b0Z D c cstar (label j) (γ j) (P j) i i.castSucc)
    (b0Z D c cstar (label j) (γ j) (P j) i i.succ)
  have heq (j : ℕ) (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      e j i t = clS g D (c (label j i))
        (aLU c cstar (label j) i.castSucc)
        (aLU c cstar (label j) i.succ) (a i) (b i)
        (bSR c cstar (label j) (γ j) (P j) i t) := by
    funext z
    exact (uWd D hN c cstar (label j) (γ j) (P j)
      hc hi (hγ j).2.2 (lU j) (hPd j) (hqj j)
      (fun i => (fMF j i).1) (fun i => (fMG j i).1) i t ht z).symm
  have hreg (j : ℕ) (i : Fin N) := uWq D c cstar
    (label j) (γ j) (P j) hc hi ab8 ctm i ρ (aWX j i).2.2.2.2.2.2.1
    (fun t ht => (hdom j i 0 (by simpa using hρ) t ht).1) (hdom j i)
  have heC (j : ℕ) (i : Fin N) (z : V) (hz : ‖z‖ < ρ) :
      Qr (fun t => e j i t z) (Icc (a i) (b i)) :=
    ((hreg j i).1 z hz).congr (fun t ht => congrFun (heq j i t ht) z)
  have hLC (j : ℕ) (i : Fin N) :
      Qr (fun t => fderiv ℝ (e j i t) 0) (Icc (a i) (b i)) :=
    (hreg j i).2.1.congr (fun t ht => congrArg (fun f : V → ℝ => fderiv ℝ f 0)
      (heq j i t ht))
  have hQC (j : ℕ) (i : Fin N) :
      Qr (fun t => fderiv ℝ (fderiv ℝ (e j i t)) 0) (Icc (a i) (b i)) :=
    (hreg j i).2.2.congr (fun t ht => congrArg
      (fun f : V → ℝ => fderiv ℝ (fderiv ℝ f) 0) (heq j i t ht))
  have hbound (j : ℕ) := uWr a b (e j)
    (fun i => (hab i).le) hsize ρ B hρ (heC j) (hLC j) (hQC j)
    (by
      intro i t ht
      rw [heq j i t ht]
      obtain ⟨h1, h2, hs, he⟩ := (huniform i (Sum.inl (label j i))
        (cf4 (label j) i.castSucc)
        (cf4 (label j) i.succ)).2 _ (hmem j i t ht)
      exact ⟨h1, h2, hs, fun z hz => he z hz.le⟩)
  have jU (j : ℕ) (i : Fin N) :=
    jzb (hc (label j i)) (hγ j).2.2 (hab i) (lU j i)
  have ow (j : ℕ) := uV1 D a b hab ha hb
    hsize (fun i => c (label j i)) (fun i => hc (label j i)) (fun i => hi (label j i))
    (fun i => (c (label j i)) ∘ γ j) (P j) (fun i => (jU j i).1)
    (fun i t ht => (c (label j i)).map_source (lU j i ht)) (hPC j)
    (by intro i t ht; rw [(jU j i).2.2 t ht]; exact hPd j i t ht)
    (by
      intro i t ht v w
      simp only [Function.comp_apply]
      rw [gtG (hc (label j i)) (hi (label j i)) (lU j i ht)]
      exact hpair j i t ht v w)
    (fun i => b0Z D c cstar (label j) (γ j) (P j) i i.castSucc)
    (fun i => b0Z D c cstar (label j) (γ j) (P j) i i.succ)
    (fun i => (fMF j i).2.1.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun i => (fMG j i).2.1.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun i => (fMF j i).2.2.1) (fun i => (fMG j i).2.2.1)
    (fun i => (fMF j i).2.2.2.1) (fun i => (fMG j i).2.2.2.1)
    (by intro i v; rw [(fMF j i).2.2.2.2]; rfl)
    (by intro i v; rw [(fMG j i).2.2.2.2]; rfl) K hK
    (by
      intro i t ht
      simp only [Function.comp_apply]
      rw [(c (label j i)).left_inv (lU j i ht)]
      exact hRm _ (bKQ j ⟨(ha i).trans ht.1, ht.2.trans (hb i)⟩))
    (hLC j) (hQC j)
  let E : ℕ → V → ℝ := fun j => fMy a b (e j)
  let Lj : ℕ → V →L[ℝ] ℝ := fun j => fMz a b (e j)
  let Qj : ℕ → V →L[ℝ] V →L[ℝ] ℝ := fun j => eOl a b (e j)
  have bqq (j : ℕ) : E j 0 = dnd g (γ j) := by
    calc
      E j 0 = ∑ i : Fin N, ∫ t in a i..b i, (aPt g (γ j) t) ^ 2 := by
        change (∑ i : Fin N, ∫ t in a i..b i, e j i t 0) = _
        apply Finset.sum_congr rfl
        intro i _
        apply intervalIntegral.integral_congr
        intro t ht
        exact uWg D (hab i) (γ j) (P j i)
          _ _ (hc (label j i)) (hi (label j i)) (hγ j).2.2 (lU j i)
          (fMF j i).2.2.1 (fMG j i).2.2.1 t
          (by simpa only [uIcc_of_le (hab i).le] using ht)
      _ = ∑ i ∈ Finset.range N, ∫ t in ant N i..ant N (i + 1),
          (aPt g (γ j) t) ^ 2 := by
        simpa only [a, b] using Fin.sum_univ_eq_sum_range
          (fun i => ∫ t in ant N i..ant N (i + 1),
            (aPt g (γ j) t) ^ 2) N
      _ = dnd g (γ j) := (uV9 N (ant N) _ hN
        (fun i _ => dBd hN i) (liH N) (fMH hN)
        htime ((bR2 g (hγ j).2.2).continuousOn.pow 2)).trans
          (liI g (γ j)).symm
  have arJ (j : ℕ) (z : V) (hz : ‖z‖ < ρ) :
      g.edist p (cstar.symm z) ≤ ENNReal.ofReal (Real.sqrt (E j z)) := by
    have hpos (i : Fin N) (t : ℝ) := oKM D hN c cstar
      (label j) (γ j) (P j) (lU j) (hqj j) i (fMF j i).1 (fMG j i).1 t z
    have htarget (i : Fin N) : MapsTo
        (fun t => cHX D c cstar (label j) (γ j) (P j) i t z)
        (Icc (a i) (b i)) (c (label j i)).target := by
      intro t ht
      change cHX D c cstar (label j) (γ j) (P j) i t z ∈ _
      rw [hpos i t]
      exact (hdom j i z hz t ht).2.2.2
    let seg : ℕ → ℝ → M := fun k => if hk : k < N then
      gwB D c cstar (label j) (γ j) (P j) ⟨k, hk⟩ z else fun _ => p
    let vertex : ℕ → M := fun k => if hk : k ≤ N then
      dBe D c cstar (label j) (γ j) (P j) ⟨k, Nat.lt_succ_of_le hk⟩ z else p
    have hv0 : vertex 0 = p := by
      dsimp only [vertex]
      rw [dif_pos (Nat.zero_le N)]
      change dBe D c cstar (label j) (γ j) (P j) 0 z = p
      rw [uWs D hN c cstar (label j) (γ j) (P j)
        (by simpa only [a, liH] using
          lU j ⟨0, hN⟩ ⟨le_rfl, (hab ⟨0, hN⟩).le⟩) z]
      exact (hγ j).1
    have hvN : vertex N = cstar.symm z := by
      dsimp only [vertex]
      rw [dif_pos le_rfl]
      change dBe D c cstar (label j) (γ j) (P j) (Fin.last N) z = _
      exact uWt D hN c cstar (label j) (γ j) (P j) (hqj j)
        (by simpa only [(hγ j).2.1] using liD)
        (by
          rw [(hγ j).2.1]
          intro i u v
          change D.k8 (fun y => cstar y i) q u v = 0
          exact hH i u v) z
    have hd := uWu g N (ant N) seg vertex
      (fun k _ => dBd hN k)
      (by rw [fMH hN, liH]; ring)
      (by
        intro k hk
        simp only [seg, dif_pos hk]
        exact uWv D c cstar (label j) (γ j) (P j)
          hc hi (hγ j).2.2 (lU j) (hPC j) ⟨k, hk⟩ z (htarget ⟨k, hk⟩))
      (by
        intro k hk
        simp only [seg, vertex, dif_pos hk, dif_pos hk.le]
        exact (oKR D hN c cstar (label j) (γ j) (P j)
          ⟨k, hk⟩ z (hdom j ⟨k, hk⟩ z hz _ ⟨le_rfl, (hab ⟨k, hk⟩).le⟩)).1)
      (by
        intro k hk
        simp only [seg, vertex, dif_pos hk, dif_pos (Nat.succ_le_of_lt hk)]
        exact (oKR D hN c cstar (label j) (γ j) (P j)
          ⟨k, hk⟩ z (hdom j ⟨k, hk⟩ z hz _ ⟨le_rfl, (hab ⟨k, hk⟩).le⟩)).2)
    have hE : E j z = ∑ k ∈ Finset.range N,
        fMB g (seg k) (ant N k) (ant N (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      change (∑ i : Fin N, ∫ t in a i..b i, e j i t z) = _
      apply Finset.sum_congr rfl
      intro i _
      simp only [seg, dif_pos i.isLt]
      exact uWb D (hc (label j i))
        (hi (label j i)) (hab i) _ _ _ _ z
        (oKS D c cstar (label j) (γ j) (P j)
          hc hi (hγ j).2.2 (lU j) (hPC j) i z) (htarget i)
    rw [hv0, hvN, ← hE] at hd
    exact hd
  let cj : ℕ → ℝ := fun j => Real.sqrt (E j 0)
  have hEpos (j : ℕ) : 0 ≤ E j 0 := (ow j).1
  have hcj (j : ℕ) : d ≤ cj j ∧ cj j ≤ R := by
    change d ≤ Real.sqrt (E j 0) ∧ Real.sqrt (E j 0) ≤ R
    rw [bqq j]
    exact ⟨Real.le_sqrt_of_sq_le (zQ j).1,
      (Real.sqrt_le_sqrt (zQ j).2).trans_eq (Real.sqrt_sq hR.le)⟩
  have uWw : Tendsto cj atTop (𝓝 d) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [cj, bqq, Real.sqrt_sq hd.le, Function.comp_def, d] using h
  have oKT (j : ℕ) : E j 0 = cj j ^ 2 := (Real.sq_sqrt (hEpos j)).symm
  let f : V → ℝ := fun z => (g.edist p (cstar.symm z)).toReal
  have hf0 : f 0 = d := by
    have hiq : cstar.symm 0 = q := by rw [← liD]; exact cstar.left_inv dl8
    simp only [f, hiq, d]
  obtain ⟨Q, r, hr, hrρ, hQ, hQ0, uWx, uWy, lix⟩ :=
    uVL f E cj Lj Qj d R K B ρ B
      hd hdR.le hK (zero_le_one.trans hB) hρ (zero_le_one.trans hB) hf0 hcj uWw oKT
      (fun j => (ow j).2.1) (fun j => (hbound j).2.1) (fun j => (hbound j).2.2.1)
      (by intro j; simpa only [← oKT j] using (ow j).2.2)
      (fun j => (hbound j).2.2.2)
      (fun j z hz => ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (arJ j z hz)) ε hε
  exact uWh g D p q cstar J σ dl8 liD ab8 ctm hJ hJd hH
    r hr Q hQ hQ0
    (fun z hz => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (arJ 0 z (hz.trans_le hrρ)))
    uWx uWy K ε lix
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {J : Set ℝ}
noncomputable def a5z (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) : bY n M J :=
  F.caM e e.isLocalDiffeomorph (fun t =>
    ((F.metric t).atF e e.isLocalDiffeomorph).abj)
@[simp] theorem eOe (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) (v w : Qb (𝓡 n) x) :
    ((F.a5z e).metric t).inner x v w =
      (F.metric t).inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) := rfl
theorem lhi (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) (v w : Qb (𝓡 n) x) :
    ((F.a5z e).connection t).e4 x v w =
      (F.connection t).e4 (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) := by
  apply ((F.a5z e).connection t).bgB
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
@[simp] theorem fMk (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) :
    ((F.a5z e).connection t).aF x =
      (F.connection t).aF (e x) := by
  apply ((F.a5z e).connection t).av9
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
@[simp] theorem ibj (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) :
    ((F.a5z e).connection t).iQ x =
      (F.connection t).iQ (e x) := by
  apply ((F.a5z e).connection t).bj7
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
@[simp] theorem oI3 (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (k : ℕ) (x : M) :
    ((F.a5z e).connection t).aah k x =
      (F.connection t).aah k (e x) := by
  apply ((F.a5z e).connection t).ckG
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun y _ => ⟨e.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun _ _ _ _ => rfl) k (mem_univ x)
theorem lhj (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) :
    ((F.a5z e).connection t).aaO x ↔
      (F.connection t).aaO (e x) := by
  apply ((F.a5z e).connection t).bOd
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
@[simp] theorem jyB (F : bY n N J)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x y : M) :
    ((F.a5z e).metric t).edist x y =
      (F.metric t).edist (e x) (e y) :=
  RiemannianMetric.cN0 _ _ e (fun _ _ _ => rfl) x y
@[simp] theorem lhk [T3Space M] [T3Space N]
    (F : bY n N J) (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) :
    mC ((F.a5z e).metric t) ↔
      mC (F.metric t) :=
  RiemannianMetric.g6m _ _ e (fun _ _ _ => rfl)
@[simp] theorem oI4 [T3Space M] [T3Space N]
    [Qi M] [Qp M] [Qi N] [Qp N]
    (F : bY n N J) (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ) (x : M) (r : ℝ) :
    ((F.a5z e).metric t).e6
        (((F.a5z e).metric t).ball x r) =
      (F.metric t).e6 ((F.metric t).ball (e x) r) :=
  RiemannianMetric.fEX _ _ e (fun _ _ _ => rfl) x r
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem u0l
    {M : Type u} [Qc M] [Qi M] [Qp M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (G : b5S N) {K0 : agd}
    (S : byd K0)
    (hK0 : G.schedule.flow.aj5 = K0)
    (hS : HEq G.schedule.schedule S)
    {bound : ℝ} (hbound : anJ * S.setup.epsilon ≤ bound) :
    anJ * G.certificate.flow.parameters.epsilon ≤ bound := by
  rw [G.gwT, G.schedule.ae7A_eq]
  cases hK0
  have hs : G.schedule.schedule = S := eq_of_heq hS
  rw [hs]
  exact hbound
theorem uZ5
    (A25 : aKf.{u})
    (G38 : ljP.{u})
    (G39 : gwU.{u})
    (G40 : d7E.{u})
    (P02 : bLV.{u})
    (G52 : ljR.{u})
    (B28 : esw.{u})
    (E34 : esx)
    (U35 : eOw)
    (S36 : eOx.{u})
    (P44 : fM1.{u})
    (L15 : fM2.{u} 3)
    (U43 : gwV.{u})
    (S45 : fM3.{u})
    (N46 : ff2.{u})
    (C47 : dQU.{u})
    (E48 : ff3.{u})
    (P48 : btn.{u})
    (V49 : fM6.{u})
    (F50 : d7H.{u})
    (G51 : jzD.{u}) :
    ∃ K0 : agd, ∃ S : byd K0,
      ∀ {M : Type u} [Qc M] [Qi M] [Qp M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [CompactSpace M] [Nonempty M],
        ∀ (N : aPs (M := M)),
          dnf (M := M) →
          ∃ G : b5S N,
          ∃ _L : bIG G.certificate.flow,
          ∃ K : aO9 (cHZ G),
          ∃ C : aRf (cHZ G) K,
            G.schedule.flow.aj5 = K0 ∧
            HEq G.schedule.schedule S ∧
            G.schedule.cH1 = dQV S ∧
            jzI G39 (cHZ G) K ∧
            eOs G40 (cHZ G) C ∧
            dBo G.certificate.flow Set.univ ∧
            (∀ t : ℝ, 0 ≤ t →
              G.certificate.flow.parameters.delta t < S.Delta 0 ∧
              G.certificate.flow.parameters.delta t ≤
                G.certificate.flow.aj5.a2X / 2 ∧
              G.certificate.flow.parameters.h t ≤
                G.certificate.flow.aj5.R₀ ^ (-1 / 2 : ℝ) / 2 ∧
              G.certificate.flow.parameters.delta t <
                G.certificate.flow.aj5.a2X ∧
              G.certificate.flow.parameters.h t <
                G.certificate.flow.aj5.R₀ ^ (-1 / 2 : ℝ)) := by
  classical
  let e38 := Classical.choose (G38.topology A25)
  have h38 := Classical.choose_spec (G38.topology A25)
  let e39 := Classical.choose G39.comparison
  have h39 := Classical.choose_spec G39.comparison
  let e40 := Classical.choose (G40.homotopy P02 G39)
  have h40 := Classical.choose_spec (G40.homotopy P02 G39)
  have mo : 0 < min e38 (min e39 e40) :=
    lt_min h38.1 (lt_min h39.1 h40.1)
  obtain ⟨K0, S, aYE, _extend, start⟩ :=
    G52.bye B28 E34 U35 S36 P44 L15 U43 S45 N46 C47 E48 P48 V49 F50 G51
      (2 * (min e38 (min e39 e40) / anJ))
      (mul_pos (by norm_num) (div_pos mo cf6))
  have hbound : anJ * S.setup.epsilon ≤ min e38 (min e39 e40) := by
    have h := (le_div_iff₀ cf6).mp
      (show S.setup.epsilon ≤ min e38 (min e39 e40) / anJ by
        linarith)
    simpa only [mul_comm] using h
  refine ⟨K0, S, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ N bLX
  obtain ⟨G, hK0, hS, hdelta⟩ :=
    start N bLX (dQV S)
      ((u0m S).antitoneOn _)
      (fun t _ => u0n S t)
      (fun j _ ht _ => u0o S j ht)
  have cQ := u0l G S hK0 hS hbound
  have u0p : anJ * G.certificate.flow.parameters.epsilon ≤ e38 :=
    cQ.trans (min_le_left _ _)
  have oMa : anJ * (cHZ G).flow.parameters.epsilon ≤ e39 :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have oMb : anJ * (cHZ G).flow.parameters.epsilon ≤ e40 :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let L := Classical.choice
    (h38.2.2 G.certificate.flow G.certificate.admissible u0p)
  let K := Classical.choice (h39.2 (cHZ G) oMa)
  have hK : jzI G39 (cHZ G) K :=
    ⟨oMa, rfl⟩
  let C := Classical.choice (h40.2 (cHZ G) oMb K hK)
  have hC : eOs G40 (cHZ G) C :=
    ⟨P02, G39, oMb, hK, rfl⟩
  have hbounds := u0q G S hK0 hdelta
  have mK : dBo G.certificate.flow Set.univ := by
    intro t _ ht
    have ht0 := G.certificate.flow.ao7
      (G.certificate.flow.aiI ht)
    exact ⟨(hbounds t ht0).2.2.2.1, (hbounds t ht0).2.2.2.2⟩
  exact ⟨G, L, K, C, hK0, hS, hdelta, hK, hC, mK, hbounds⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow}
  {aNP : cRb D.flow W}
theorem uZS
    (Q : dBl D W aNP)
    (bhg : ffZ.{u})
    (d7F : gwS.{u})
    (fMW : icn.{u})
    (T : ℝ) (hT : T ∈ D.flow.vO) (hT_nonneg : 0 ≤ T)
    (uZT :
      ∀ J : fMX D W aNP Q.ff0 T hT,
        bLW (cRd.profile (fMY Q J bhg)
          (ff1 Q J bhg) (d7G Q J bhg).2.estimate)
          T < 0) :
    IsEmpty (D.flow.slice T).carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, packages, hcover⟩ := Q.oL1 T hT
  obtain ⟨i, _hi⟩ := hcover x
  let J := packages i
  obtain ⟨C69⟩ := uZU Q J bhg d7F fMW
  let negative : ljL D W J.P (fMY Q J bhg)
      (ff1 Q J bhg) (d7G Q J bhg).2.estimate C69 :=
    { B := ⟨T, hT_nonneg, le_rfl⟩
      oL2 := uZT J
      uZV := ⟨x⟩ }
  exact (Classical.choice (uZX D W J.P
    (fMY Q J bhg) (ff1 Q J bhg)
    (d7G Q J bhg).2.estimate C69 negative)).contradiction
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow}
  {aNP : cRb D.flow W}
noncomputable def esv (Q : dBl D W aNP) : ℝ :=
  ((2 + jzy Q / (2 * Real.pi)) ^ 4 - 1) / 4
theorem oL3 (Q : dBl D W aNP) :
    0 ≤ esv Q :=
  (oL0 (jzy Q) (oLZ Q)).1
theorem uZY
    {M : Type u} [Qc M] [Qi M] [Qp M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M]
    {N : aPs (M := M)} {G : b5S N}
    (input : jzA N G) :
    esv input.continuation ∈ input.D.flow.vO := by
  rw [input.gwT, G.certificate.azJ]
  exact oL3 input.continuation
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem u0G [T2Space M] [SecondCountableTopology M]
    (ag7 : aVC.{u}) (hcompact : Qm (univ : Set M))
    (g h : RiemannianMetric 3 M) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    {d : ℝ} (hd : 0 < d)
    (ano : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      g.inner x v v ≤ d * h.inner x v v)
    (F : ContinuousMap abk (yW (M := M)))
    (aag : a0w F) : bCs h F ≤ c * bCs g F := by
  obtain ⟨a, ha⟩ := (ag7.family h hcompact F aag).attained
  rw [← ha]
  exact (u0F g h hc hbound hd ano (F a)).trans
    (mul_le_mul_of_nonneg_left
      (le_csSup (ag7.family g hcompact F aag).h5g ⟨a, rfl⟩) hc.le)
theorem u0H [T2Space M] [SecondCountableTopology M]
    (ag7 : aVC.{u}) (hcompact : Qm (univ : Set M))
    (g h : RiemannianMetric 3 M) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      h.inner x v v ≤ c * g.inner x v v)
    {d : ℝ} (hd : 0 < d)
    (ano : ∀ x : M, ∀ v : Qb (𝓡 3) x,
      g.inner x v v ≤ d * h.inner x v v)
    (F : ContinuousMap abk (yW (M := M)))
    (aag : a0w F) :
    b04 h F ≤ c * b04 g F := by
  have hle : b04 h F / c ≤ b04 g F := by
    apply le_csInf (ag7.ff5 g hcompact F aag).nonempty
    rintro _ ⟨G, hG, hFG, rfl⟩
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ bCs h G := (ag7.ff5 h hcompact F aag).jzJ G hG hFG
      _ ≤ c * bCs g G :=
        u0G ag7 hcompact g h hc hbound hd ano G hG
      _ = _ := mul_comm _ _
  exact (div_le_iff₀ hc).mp hle |>.trans_eq (mul_comm _ _)
theorem u0z (ag7 : aVC.{u})
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁) (t : Icc t₀ t₁) :
    ContinuousAt (bhh P) t := by
  let : T2Space M := P.hausdorff
  let : SecondCountableTopology M := P.eK6
  have hcont : Qr
      (fun p : ℝ × M => (P.flow.connection p.1).iQ p.2)
      (Icc t₀ t₁ ×ˢ univ) := by
    have h := (aaH.contMDiffOn_flow_curvatureDerivativeEnergy P.flow 0).continuousOn.sqrt
    apply h.congr
    intro p _hp
    dsimp only
    rw [aO.aXU]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod P.compact).exists_bound_of_continuousOn hcont
  let D := 3 * max B 0
  have kq (r : ℝ) (hr : r ∈ Icc t₀ t₁) (x : M) :
      (P.flow.connection r).iQ x ≤ max B 0 :=
    (le_abs_self _).trans ((hB (r, x) ⟨hr, mem_univ x⟩).trans (le_max_left _ _))
  have m5 (r : ℝ) (hr : r ∈ Icc t₀ t₁) (x : M)
      (v : Qb (𝓡 3) x) :
      |(P.flow.connection r).e4 x v v| ≤ D * (P.flow.metric r).inner x v v := by
    have hv : 0 ≤ (P.flow.metric r).inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((P.flow.metric r).pos x v hv).le
    have xg : (3 : ℝ) * (P.flow.connection r).iQ x ≤ D :=
      mul_le_mul_of_nonneg_left (kq r hr x) (by norm_num)
    exact (aaH.cz7 (P.flow.connection r) x v).trans
      (mul_le_mul_of_nonneg_right xg hv)
  have oT (a b : Icc t₀ t₁) :
      bhh P b ≤ Real.exp ((2 * D) * |b.1 - a.1|) * bhh P a := by
    apply u0H ag7 P.compact
      (P.flow.metric a.1) (P.flow.metric b.1) (Real.exp_pos _)
      (fun x v => (P.flow.cHo (convex_Icc t₀ t₁) Subset.rfl
        x v D (fun r hr => m5 r hr x v) a.2 b.2).2)
      (Real.exp_pos ((2 * D) * |a.1 - b.1|))
      (fun x v => (P.flow.cHo (convex_Icc t₀ t₁) Subset.rfl
        x v D (fun r hr => m5 r hr x v) b.2 a.2).2) P.family P.cQd
  let E : Icc t₀ t₁ → ℝ := fun s => Real.exp ((2 * D) * |s.1 - t.1|)
  have hE : Qq E := Real.continuous_exp.comp
    ((continuous_subtype_val.sub continuous_const).abs.const_mul (2 * D))
  have hEpos (s : Icc t₀ t₁) : 0 < E s := Real.exp_pos _
  have hEt : E t = 1 := by simp [E]
  have j4 (s : Icc t₀ t₁) : bhh P s ≤ E s * bhh P t := oT t s
  have jG (s : Icc t₀ t₁) : bhh P t / E s ≤ bhh P s := by
    apply (div_le_iff₀ (hEpos s)).mpr
    have h := oT s t
    simpa only [E, abs_sub_comm t.1 s.1, mul_comm] using h
  have hconstant : ContinuousAt (fun _ : Icc t₀ t₁ => bhh P t) t := continuousAt_const
  have u0I : Tendsto (fun s => bhh P t / E s) (𝓝 t) (𝓝 (bhh P t)) := by
    have hh : Tendsto (fun s => bhh P t / E s) (𝓝 t)
        (𝓝 (bhh P t / E t)) :=
      hconstant.tendsto.div hE.continuousAt.tendsto (hEpos t).ne'
    simpa only [hEt, div_one] using hh
  have u0J : Tendsto (fun s => E s * bhh P t) (𝓝 t) (𝓝 (bhh P t)) := by
    have hh : Tendsto (fun s => E s * bhh P t) (𝓝 t)
        (𝓝 (E t * bhh P t)) := hE.continuousAt.tendsto.mul hconstant.tendsto
    simpa only [hEt, one_mul] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le u0I u0J jG j4
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem bcl [T2Space M]
    (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    IsOpen (g.ball p r) := by
  letI : Jd M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Jb (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have hcont : Qq (fun y => g.edist p y) :=
    continuous_const.edist continuous_id
  change IsOpen {y | g.edist p y < ENNReal.ofReal r}
  exact isOpen_lt hcont continuous_const
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem oOh
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (F : bY n C K.domain) (d7 : F.metric = B.metric.metric)
    (hRm : ∀ (t : (G.oZ.interval K).Point) (c : C),
      (F.connection t.val).iQ c =
        bfH G.wC (B.embedding.tol9 (t, c)))
    {s : ℝ} (hs : s ∈ K.domain) (c d : C) :
    (G.slices T).abN.edist (B.aSP c) (B.aSP d) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (r⁻¹) ^ 2 * (T - s))) *
        (F.metric s).edist c d := by
  have hsT : s ≤ T := by
    rw [B.dQ7] at hs
    exact hs.2
  have hsource : Qg (𝓡 n) (𝓡 n) 1 B.aSP :=
    contMDiffOn_univ.mp (B.ic9.of_le (by simp))
  apply RiemannianMetric.d36
    (F.metric s) (G.slices T).abN hsource (Real.exp_pos _) _ c d
  intro z v
  have hbound : ∀ τ ∈ Set.Icc s T,
      (F.connection τ).iQ z ≤ (r⁻¹) ^ 2 := by
    intro τ hτ
    have hτK : τ ∈ K.domain := F.interval.out hs B.aKG hτ
    rw [hRm ⟨τ, hτK⟩ z]
    exact B.apC ⟨τ, hτK⟩ z
  have hnorm : (G.slices T).abN.cV (B.aSP z)
      (mfderiv (𝓡 n) (𝓡 n) B.aSP z v) = (F.metric T).cV z v := by
    rw [d7]
    exact congrArg Real.sqrt (oOe j5 B z v v)
  rw [hnorm]
  exact (aaH.tangentNorm_comparison_at_of_curvature_bound F hs B.aKG hsT
    (sq_nonneg _) z hbound v).2
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem u6V
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (t : (G.oZ.interval K).Point) :
    ∃ f : (G.slices T).Point → (G.slices t.val).Point,
      Qn (𝓡 n) (𝓡 n) ∞ f ((G.slices T).abN.ball x r) ∧
      (∀ c : C, f (B.aSP c) =
        aFR B.embedding.toaFv G.slices t c) ∧
      ∀ z ∈ (G.slices T).abN.ball x r,
        ∀ v : Qb (𝓡 n) z,
          (G.slices t.val).abN.cV (f z)
            (mfderiv (𝓡 n) (𝓡 n) f z v) ≤
          Real.exp ((n : ℝ) * (r⁻¹) ^ 2 * (T - t.val)) *
            (G.slices T).abN.cV z v := by
  have hx : x ∈ (G.slices T).abN.ball x r := by
    let : Bundle.RiemannianBundle
        (Qb (𝓡 n) : (G.slices T).Point → Type _) :=
      ⟨(G.slices T).abN.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 n) x x < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self, ENNReal.ofReal_pos]
    exact B.radius_pos
  obtain ⟨c0, _⟩ := B.da4.symm ▸ hx
  let : Nonempty C := ⟨c0⟩
  have hlocal : Qw (𝓡 n) (𝓡 n) ∞ B.aSP := by
    rw [← lkN B]
    exact dnm B.embedding.toaFv
      G.slices B.metric.toaX3 ⟨T, B.aKG⟩
  have hU : IsOpen ((G.slices T).abN.ball x r) := by
    rw [← B.da4]
    exact hlocal.isOpen_range
  have hinv := hlocal.u5T B.d7Q.injective
  rw [B.da4] at hinv
  let m := aFR B.embedding.toaFv G.slices t
  have hm : Qg (𝓡 n) (𝓡 n) ∞ m :=
    (dnm B.embedding.toaFv
      G.slices B.metric.toaX3 t).contMDiff
  let f := m ∘ Function.invFun B.aSP
  have hf : Qn (𝓡 n) (𝓡 n) ∞ f ((G.slices T).abN.ball x r) :=
    hm.comp_contMDiffOn hinv
  have aMW (c : C) : f (B.aSP c) = m c := by
    dsimp only [f, Function.comp_apply]
    rw [Function.leftInverse_invFun B.d7Q.injective c]
  refine ⟨f, hf, aMW, ?_⟩
  intro z hz v
  obtain ⟨c, rfl⟩ := B.da4.symm ▸ hz
  obtain ⟨w, hw⟩ := ((hlocal c).mfderivToContinuousLinearEquiv (by simp)).surjective v
  change mfderiv (𝓡 n) (𝓡 n) B.aSP c w = v at hw
  have hcomp : f ∘ B.aSP = m := funext aMW
  have hchain := congrArg (fun A => A w)
    (mfderiv_comp c ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      ((hlocal c).mdifferentiableAt (by simp)))
  rw [hcomp] at hchain
  change mfderiv (𝓡 n) (𝓡 n) m c w =
    mfderiv (𝓡 n) (𝓡 n) f (B.aSP c)
      (mfderiv (𝓡 n) (𝓡 n) B.aSP c w) at hchain
  have H := j5.gauges X time I G.e9 G.slices G.oZ G.jN G.wC
  obtain ⟨D⟩ := H.ic2 C K B.embedding.toaFv
    B.metric.toaX3
  have aJ9 := H.fge C K B.embedding.toaFv
    B.metric.toaX3 D
  have hnorm : (G.slices t.val).abN.cV (f (B.aSP c))
      (mfderiv (𝓡 n) (𝓡 n) f (B.aSP c) v) =
      (B.metric.metric t.val).cV c w := by
    rw [← hw, ← hchain, aMW c]
    exact congrArg Real.sqrt (aJ9.dnl t c w w)
  have yP : (G.slices T).abN.cV (B.aSP c) v =
      (B.metric.metric T).cV c w := by
    rw [← hw]
    exact congrArg Real.sqrt (oOe j5 B c w w)
  obtain ⟨F, d7, hRm, _⟩ := idg j5 B
  have htT : t.val ≤ T := by
    have ht : t.val ∈ K.domain := t.property
    rw [B.dQ7] at ht
    exact ht.2
  have kq : ∀ s ∈ Icc t.val T, (F.connection s).iQ c ≤ (r⁻¹) ^ 2 := by
    intro s hs
    have hsK := F.interval.out t.property B.aKG hs
    rw [hRm ⟨s, hsK⟩ c]
    exact B.apC ⟨s, hsK⟩ c
  have acM := (aaH.tangentNorm_comparison_at_of_curvature_bound F t.property B.aKG
    htT (sq_nonneg r⁻¹) c kq w).1
  have h := mul_le_mul_of_nonneg_left acM
    (Real.exp_pos ((n : ℝ) * (r⁻¹) ^ 2 * (T - t.val))).le
  have hexp : Real.exp ((n : ℝ) * (r⁻¹) ^ 2 * (T - t.val)) *
      Real.exp (-(n : ℝ) * (r⁻¹) ^ 2 * (T - t.val)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  rw [← mul_assoc, hexp, one_mul, d7] at h
  rw [hnorm, yP]
  exact h
end PoincareMT.Generalized.asS
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem pk7
    {n : ℕ} {M : ℕ → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k))
    (φ ψ : ∀ k, Qa ℝ (Fin n) → M k)
    {U Ω : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U)
    (hφ : ∀ k, Qn (𝓡 n) (𝓡 n) ∞ (φ k) U)
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qk ℝ ∞ B U)
    (bfW : ∀ m K, Qm K → K ⊆ U → Qx
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (φ k)))
      (iteratedFDeriv ℝ m B) atTop K)
    (a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (ha : ∀ᶠ k in atTop, Qy ℝ ∞ (a k))
    (bDe : ∀ m K, Qm K → Qx
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K)
    (heq : ∀ᶠ k in atTop, EqOn (ψ k) (φ k ∘ a k) Ω) :
    ∀ m K, Qm K → K ⊆ Ω → Qx
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (ψ k)))
      (iteratedFDeriv ℝ m B) atTop K := by
  have bfK : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qk ℝ ∞ ((g k).c7 (φ k)) W := by
    intro x hx
    refine ⟨U, hU, hx, Eventually.of_forall fun k y hy => ?_⟩
    exact ((g k).aii
      ((hφ k).contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨_, b0y⟩ := jME hU hΩ
    hB contDiff_id.contDiffOn (fun _ hx => hΩU hx) bfK
    (fun x hx => ⟨Ω, hΩ, hx, ha.mono fun _ hk => hk.contDiffOn⟩)
    bfW (fun m K hK _ => bDe m K hK)
  have lIU : ∀ m K, Qm K → K ⊆ Ω → Qx
      (fun k => iteratedFDeriv ℝ m (fun y =>
        ((g k).c7 (φ k) (a k y)).bilinearComp
          (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)))
      (iteratedFDeriv ℝ m B) atTop K := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.bilinearComp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_flip] using b0y
  intro m K hK hKΩ
  apply jMF hΩ ?_ m hK hKΩ
  intro x hx
  obtain ⟨C, hC, hxC, hCΩ⟩ := exists_compact_between isCompact_singleton hΩ
    (singleton_subset_iff.mpr hx)
  have hzero : Qx a id atTop C := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn (bDe 0 C hC)
  obtain ⟨T, _, hTU, hmap⟩ := evL hC hU
    continuous_id.continuousOn (fun _ hy => hΩU (hCΩ hy)) hzero
  refine ⟨interior C, isOpen_interior, hxC (mem_singleton x),
    interior_subset.trans hCΩ,
    (fun k y => ((g k).c7 (φ k) (a k y)).bilinearComp
      (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)), B, ?_, fun _ _ => rfl, ?_⟩
  · filter_upwards [ha, heq, hmap] with k hka hke hkm y hy
    have iJ : ψ k =ᶠ[𝓝 y] φ k ∘ a k :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds (hCΩ (interior_subset hy)), hke⟩
    have hd := mfderiv_comp y
      (((hφ k).contMDiffAt (hU.mem_nhds (hTU (hkm (interior_subset hy))))).mdifferentiableAt
        (by simp)) (hka.differentiable (by simp) y).mdifferentiableAt
    rw [← iJ.mfderiv_eq, mfderiv_eq_fderiv] at hd
    ext v w
    change (g k).inner (ψ k y) (mfderiv (𝓡 n) (𝓡 n) (ψ k) y v)
      (mfderiv (𝓡 n) (𝓡 n) (ψ k) y w) =
      (g k).inner (φ k (a k y))
        (mfderiv (𝓡 n) (𝓡 n) (φ k) (a k y) (fderiv ℝ (a k) y v))
        (mfderiv (𝓡 n) (𝓡 n) (φ k) (a k y) (fderiv ℝ (a k) y w))
    rw [hd, iJ.self_of_nhds]
    rfl
  · intro l C' hC' lIV
    exact lIU l C' hC' (lIV.trans (interior_subset.trans hCΩ))
end PoincareMT.RiemannianMetric
namespace PoincareMT.adN
theorem bv5.wwo
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, ContMDiff (𝓡 n) (𝓡 n) ∞ (e k i))
    (g : ∀ k, RiemannianMetric n (M k))
    (B : ι → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (U i))
    (bfW : ∀ i m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((g k).c7 (aeT U hU (e k i))))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (ayf : bv5 U hU O e F V) :
    ∀ q ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
      q ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
      ∀ m K, IsCompact K → K ⊆ Subtype.val '' W → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          ((g k).c7 (aeT U hU (F k ∘ O.include i))))
        (iteratedFDeriv ℝ m (B i)) atTop K := by
  intro q hq
  obtain ⟨i, W, hW, hqW, hWV, a, ha, bDe, oA⟩ := ayf q hq
  refine ⟨i, W, hW, hqW, hWV, ?_⟩
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  apply RiemannianMetric.pk7 g
    (fun k => aeT U hU (e k i))
    (fun k => aeT U hU (F k ∘ O.include i))
    (hU i) ((hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hW)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    (fun k => caY U hU (hsmooth k i))
    (B i) (hB i) (bfW i) a ha bDe
  filter_upwards [oA] with k hk
  rintro _ ⟨y, hy, rfl⟩
  simpa only [a6H, Function.comp_apply] using hk y hy
end PoincareMT.adN
namespace PoincareMT.RiemannianMetric
theorem wwp
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k))
    (Φ : ∀ k, ι → PartialDiffeomorph (𝓡 n) (𝓡 n)
      (Qa ℝ (Fin n)) (M k) ∞)
    (hsource : ∀ k i, U i ⊆ (Φ k i).source)
    (h : ι → RiemannianMetric n (Qa ℝ (Fin n)))
    (qO : ∀ i m K, Qm K → K ⊆ U i → Qx
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (Φ k i)))
      (iteratedFDeriv ℝ m (h i).jd) atTop K)
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (ayf : adN.bv5 U hU O (fun k i x => Φ k i x) F V) :
    ∀ q ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
      q ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
      ∀ m K, Qm K → K ⊆ Subtype.val '' W → Qx
        (fun k => iteratedFDeriv ℝ m ((g k).c7
          (adN.aeT U hU (F k ∘ O.include i))))
        (iteratedFDeriv ℝ m (h i).jd) atTop K := by
  apply adN.bv5.wwo
    U hU O (fun k i x => Φ k i x) ?_ g (fun i => (h i).jd)
    (fun i x _ => ((h i).afL x).contDiffWithinAt) ?_ ayf
  · let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    intro k i
    exact (jMG (Φ k i) (U i) (hU i)
      (hsource k i)).contMDiff
  · intro i m K hK hKU
    apply (qO i m K hK hKU).congr
    apply Eventually.of_forall
    intro k
    exact (baA (hU i)
      (fun x hx => (g k).lIW U hU i
        (Φ k i) hx) m).symm.mono hKU
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
section v5n
open Manifold Filter
theorem vNp
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C : ℝ} (hT : 0 < T) (F : bY n M (Ico 0 T))
    (hRm : ∀ s ∈ Ico 0 T, ∀ x : M,
      (F.connection s).iQ x ≤ C) :
    let A : ℝ := 2 * (n : ℝ) * max C 0
    ∃ gT : RiemannianMetric n M,
      (∀ x : M, ∀ v : TangentSpace (𝓡 n) x,
        Real.exp (-(A * T)) * (F.metric 0).inner x v v ≤ gT.inner x v v ∧
        gT.inner x v v ≤ Real.exp (A * T) * (F.metric 0).inner x v v) ∧
      (∀ x : M, ∀ u v : TangentSpace (𝓡 n) x,
        Tendsto (fun s => (F.metric s).inner x u v) (𝓝[<] T)
          (𝓝 (gT.inner x u v)) ∧
        ∀ s ∈ Ico 0 T,
          |(F.metric s).inner x u v - gT.inner x u v| ≤
            A * Real.exp (A * T) * (T - s) *
              (F.metric 0).cV x u *
              (F.metric 0).cV x v) ∧
      (∀ a : ℝ, 0 < a → a < T → ∀ x0 : M,
        let V := EuclideanSpace ℝ (Fin n)
        let c := chartAt V x0
        let e := trivializationAt V (TangentSpace (𝓡 n)) x0
        let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        let G := fun (s : ℝ) (i j : Fin n) (z : V) =>
          (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
        let GT := fun (i j : Fin n) (z : V) =>
          gT.inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
        ∀ q : ℕ, ∀ K : Set V, IsCompact K → K ⊆ c.target →
          (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ico a T, ∀ z ∈ K,
            ∀ i j : Fin n,
              ‖iteratedFDeriv ℝ q (G s i j) z -
                  iteratedFDeriv ℝ q (GT i j) z‖ ≤ L * (T - s)) ∧
          (∀ i j : Fin n,
            TendstoUniformlyOn (fun s z => iteratedFDeriv ℝ q (G s i j) z)
              (iteratedFDeriv ℝ q (GT i j)) (𝓝[<] T) K)) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let A : ℝ := 2 * (n : ℝ) * max C 0
  let d := Real.exp (-(A * T))
  have hd : 0 < d := Real.exp_pos _
  have adh := o46 hT F hRm
  let ι := fun x : M => Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let b := fun x : M => (F.metric 0).orthonormalBasis x
  let p := fun (x : M) (i : ι x) => (F.metric 0).inner x (b x i)
  have hlim (x : M) (i j : ι x) := (adh.2 x (b x i) (b x j)).2
  choose lam aq3 using hlim
  let B := fun x : M => ∑ i : ι x, ∑ j : ι x,
    lam x i j • (p x i).smulRight (p x j)
  have azW (x : M) (v : TangentSpace (𝓡 n) x) :
      ∑ i : ι x, p x i v • b x i = v := by
    exact (b x).sum_repr' v
  have fcB (x : M) (v w : TangentSpace (𝓡 n) x) :
      B x v w = ∑ i : ι x, ∑ j : ι x, lam x i j * (p x i v * p x j w) := by
    simp only [B, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hexpand (s : ℝ) (x : M) (v w : TangentSpace (𝓡 n) x) :
      (F.metric s).inner x v w = ∑ i : ι x, ∑ j : ι x,
        (F.metric s).inner x (b x i) (b x j) * (p x i v * p x j w) := by
    calc
      _ = (F.metric s).inner x (∑ i : ι x, p x i v • b x i)
          (∑ j : ι x, p x j w • b x j) := by rw [azW, azW]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have a7x (x : M) (v w : TangentSpace (𝓡 n) x) :
      Tendsto (fun s => (F.metric s).inner x v w) (𝓝[<] T) (𝓝 (B x v w)) := by
    have heq : (fun s => (F.metric s).inner x v w) =
        (fun s => ∑ i : ι x, ∑ j : ι x,
          (F.metric s).inner x (b x i) (b x j) * (p x i v * p x j w)) :=
      funext (fun s => hexpand s x v w)
    rw [heq, fcB]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _
      (fun j _ => (aq3 x i j).1.mul tendsto_const_nhds))
  have hsymm (x : M) (v w : TangentSpace (𝓡 n) x) : B x v w = B x w v := by
    have he : (fun s => (F.metric s).inner x v w) =
        (fun s => (F.metric s).inner x w v) := funext (fun s => (F.metric s).symm x v w)
    have hh := a7x x v w
    rw [he] at hh
    exact tendsto_nhds_unique hh (a7x x w v)
  have hdom : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hdiag (x : M) (v : TangentSpace (𝓡 n) x) :
      d * (F.metric 0).inner x v v ≤ B x v v ∧
      B x v v ≤ Real.exp (A * T) * (F.metric 0).inner x v v := by
    constructor
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds (a7x x v v)
        (hdom.mono (fun s hs => (adh.1 s hs x v).1))
    · exact le_of_tendsto_of_tendsto (a7x x v v) tendsto_const_nhds
        (hdom.mono (fun s hs => (adh.1 s hs x v).2))
  have hpos (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) : 0 < B x v v :=
    (mul_pos hd ((F.metric 0).pos x v hv)).trans_le (hdiag x v).1
  have hunit (x : M) : Bornology.IsVonNBounded ℝ {v | B x v v < 1} := by
    apply (NormedSpace.isVonNBounded_ball ℝ (TangentSpace (𝓡 n) x)
      (Real.sqrt d⁻¹)).subset
    intro v hv
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : (F.metric 0).inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hsq : ‖v‖ ^ 2 < d⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hd]
      have hh := (hdiag x v).1.trans_lt hv
      rw [hnorm] at hh
      nlinarith only [hh]
    nlinarith only [hsq, norm_nonneg v, Real.sqrt_nonneg d⁻¹,
      Real.sq_sqrt (inv_nonneg.mpr hd.le)]
  have hcoeff (a : ℝ) (ha : 0 < a) (haT : a < T) (x0 : M) :
      let c := chartAt V x0
      let e := trivializationAt V (TangentSpace (𝓡 n)) x0
      let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      let G := fun (s : ℝ) (i j : Fin n) (z : V) =>
        (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
      let GT := fun (i j : Fin n) (z : V) =>
        B (c.symm z) (E i (c.symm z)) (E j (c.symm z))
      ∀ i j : Fin n, ContDiffOn ℝ ∞ (GT i j) c.target ∧
        ∀ q : ℕ, ∀ K : Set V, IsCompact K → K ⊆ c.target →
          (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ico a T, ∀ z ∈ K,
            ‖iteratedFDeriv ℝ q (G s i j) z -
              iteratedFDeriv ℝ q (GT i j) z‖ ≤ L * (T - s)) ∧
          TendstoUniformlyOn (fun s z => iteratedFDeriv ℝ q (G s i j) z)
            (iteratedFDeriv ℝ q (GT i j)) (𝓝[<] T) K := by
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let G := fun (s : ℝ) (i j : Fin n) (z : V) =>
      (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    let GT := fun (i j : Fin n) (z : V) =>
      B (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    dsimp only
    intro i j
    have hbase {z : V} (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
    have hE (k : Fin n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (E k)) e.baseSet := e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb k
    have acg (s : ℝ) : RiemannianMetric.ahF
        (fun _ : ℝ => F.metric s) Set.univ :=
      ((F.metric s).contMDiff.comp contMDiff_snd).contMDiffOn
    have hf (s : ℝ) : ContDiffOn ℝ ∞ (G s i j) c.target := by
      have hp := (contMDiffOn_family_metric_pair (acg s)
        (E i) (E j) (hE i) (hE j)).comp
          (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
            (fun y : M => ((0 : ℝ), y)) e.baseSet from
            contMDiffOn_const.prodMk contMDiffOn_id)
          (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
      exact (hp.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
        (fun z hz => hbase hz)).contDiffOn
    have qO (q : ℕ) (K : Set V) (hK : IsCompact K) (hKU : K ⊆ c.target) :
        ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ico a T, ∀ t ∈ Ico a T, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ q (G t i j) z - iteratedFDeriv ℝ q (G s i j) z‖ ≤
            L * |t - s| := by
      obtain ⟨B0, R, hB0, hR, hb, hr, hlip⟩ :=
        vTF hT F hRm ha haT x0 hK hKU q
      exact ⟨R, hR, fun s hs t ht z hz => hlip q le_rfl s hs t ht z hz i j⟩
    obtain ⟨fT, hsm, hrest⟩ := vOa
      c.open_target haT (fun s => G s i j) (fun s _ => hf s) qO
    have heq (z : V) (hz : z ∈ c.target) : fT z = GT i j z := by
      have hzero := ((hrest 0 {z} isCompact_singleton
        (singleton_subset_iff.mpr hz)).2).tendsto_at (mem_singleton z)
      have hv := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto
        (iteratedFDeriv ℝ 0 fT z)).comp hzero
      change Tendsto (fun s => (iteratedFDeriv ℝ 0 (G s i j) z) 0) (𝓝[<] T)
        (𝓝 ((iteratedFDeriv ℝ 0 fT z) 0)) at hv
      simp only [iteratedFDeriv_zero_apply] at hv
      exact tendsto_nhds_unique hv (a7x (c.symm z) (E i (c.symm z)) (E j (c.symm z)))
    refine ⟨hsm.congr (fun z hz => (heq z hz).symm), ?_⟩
    intro q K hK hKU
    have o9t (z : V) (hz : z ∈ c.target) :
        iteratedFDeriv ℝ q fT z = iteratedFDeriv ℝ q (GT i j) z := by
      have acP : fT =ᶠ[𝓝 z] GT i j := by
        filter_upwards [c.open_target.mem_nhds hz] with y hy
        exact heq y hy
      exact (acP.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds
    obtain ⟨⟨L, hL, hb⟩, hu⟩ := hrest q K hK hKU
    constructor
    · refine ⟨L, hL, ?_⟩
      intro s hs z hz
      simpa only [o9t z (hKU hz)] using hb s hs z hz
    · exact hu.congr_right (fun z hz => o9t z (hKU hz))
  have hsmooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) x (B x)) := by
    intro x0
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let BC := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ) x0 y x0 y (B y)
    let P : Fin n → Fin n → V →L[ℝ] V →L[ℝ] ℝ :=
      fun i j => (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)
    have hx0 : x0 ∈ e.baseSet := mem_baseSet_trivializationAt V (TangentSpace (𝓡 n)) x0
    have bXk {y : M} (hy : y ∈ e.baseSet) (i : Fin n) :
        E i y = e.symmL ℝ y (cb i) := by
      dsimp only [E]
      rw [e.localFrame_apply_of_mem_baseSet cb hy]
      simp only [Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply]
      exact (Trivialization.symmL_apply (R := ℝ) e hy (cb i)).symm
    have imn {y : M} (hy : y ∈ e.baseSet) (v : V) :
        e.symmL ℝ y v = ∑ i : Fin n, v i • E i y := by
      have hv : v = ∑ i : Fin n, v i • cb i := by
        simpa only [cb, EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      calc
        _ = e.symmL ℝ y (∑ i : Fin n, v i • cb i) := congrArg (e.symmL ℝ y) hv
        _ = _ := by simp only [map_sum, map_smul, bXk hy]
    have lB3 {y : M} (hy : y ∈ e.baseSet) :
        BC y = ∑ i : Fin n, ∑ j : Fin n, B y (E i y) (E j y) • P i j := by
      ext v w
      dsimp only [BC]
      rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hy hy (by simp)]
      rw [← Trivialization.symmL_apply (R := ℝ) e hy v,
        ← Trivialization.symmL_apply (R := ℝ) e hy w]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      rw [imn hy, imn hy]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, Finset.mul_sum, P]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change w j * (v i * B y (E i y) (E j y)) =
        B y (E i y) (E j y) * (v i * w j)
      ring
    have hscalar (i j : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => B y (E i y) (E j y)) e.baseSet := by
      have hh := (hcoeff (T / 2) (by linarith) (by linarith) x0 i j).1
      have hc := hh.contMDiffOn.comp
        (contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := x0))
        (fun y hy => c.map_source hy)
      have hc' : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun y => B y (E i y) (E j y)) c.source :=
        hc.congr (fun y hy => by dsimp only [Function.comp_def]; rw [c.left_inv hy])
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hc'
    have hsum : ContMDiffOn (𝓡 n) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞
        (fun y => ∑ i : Fin n, ∑ j : Fin n, B y (E i y) (E j y) • P i j) e.baseSet :=
      contMDiffOn_finsetSum (fun i _ => contMDiffOn_finsetSum (fun j _ =>
        (hscalar i j).smul contMDiffOn_const))
    have hBC : ContMDiffAt (𝓡 n) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ BC x0 :=
      (hsum.contMDiffAt (e.open_baseSet.mem_nhds hx0)).congr_of_eventuallyEq
        (by
          filter_upwards [e.open_baseSet.mem_nhds hx0] with y hy
          exact lB3 hy)
    exact (contMDiffAt_hom_bundle (fun y =>
      (TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) y (B y) :
        TotalSpace (V →L[ℝ] V →L[ℝ] ℝ)
          (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)))).mpr
      ⟨contMDiffAt_id, hBC⟩
  let gT : RiemannianMetric n M :=
    { inner := B, symm := hsymm, pos := hpos, isVonNBounded := hunit, contMDiff := hsmooth }
  refine ⟨gT, hdiag, ?_, ?_⟩
  · intro x v w
    obtain ⟨L, hL, hbound⟩ := (adh.2 x v w).2
    have heq : L = B x v w := tendsto_nhds_unique hL (a7x x v w)
    exact ⟨a7x x v w, fun s hs => by simpa only [heq] using hbound s hs⟩
  · intro a ha haT x0
    dsimp only
    intro q K hK hKU
    have hpair := fun i j : Fin n => (hcoeff a ha haT x0 i j).2 q K hK hKU
    choose L hL hb using (fun i j : Fin n => (hpair i j).1)
    constructor
    · refine ⟨∑ i : Fin n, ∑ j : Fin n, L i j,
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hL i j)), ?_⟩
      intro s hs z hz i j
      apply (hb i j s hs z hz).trans
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs.2.le)
      exact (Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => hL i k)
        (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
              Finset.sum_nonneg (fun l _ => hL k l)) (Finset.mem_univ i))
    · exact fun i j => (hpair i j).2
end v5n
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap ContDiff LineDeriv
noncomputable section
namespace PoincareMT.fJC
open bOV bIl bFo
section v3r
variable {ι H : Type*} [Fintype ι] [Qh H] [InnerProductSpace ℝ H]
def dch (w : ι → H) : ℝ := Real.sqrt (∑ i, ‖w i‖ ^ 2)
theorem o82 (w : ι → H) : 0 ≤ dch w := Real.sqrt_nonneg _
theorem o83 (w : ι → H) : dch w ^ 2 = ∑ i, ‖w i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
theorem lBO (w : ι → H) (i : ι) : ‖w i‖ ≤ dch w := by
  apply (sq_le_sq₀ (norm_nonneg _) (o82 w)).mp
  rw [o83]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
theorem v3s (v w : ι → H) (r : ι → ι → H) {B : ℝ}
    (hB : 0 ≤ B) (hr : ∀ i j, ‖r i j‖ ≤ B * ‖v i‖) :
    |∑ i, ∑ j, inner ℝ (r i j) (w j)| ≤
      (Fintype.card ι : ℝ) * B * (∑ i, ‖v i‖) * dch w := by
  calc
    _ ≤ ∑ i, ∑ j, |inner ℝ (r i j) (w j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ _j : ι, B * ‖v i‖ * dch w := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hr i j) (lBO w j) (norm_nonneg _)
          (mul_nonneg hB (norm_nonneg _)))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
theorem v3t (w : ι → H) {ell C : ℝ}
    (aZT : 0 < ell) (hC : 0 ≤ C)
    (zQ : ell * dch w ^ 2 ≤ C * dch w) :
    dch w ≤ C / ell := by
  by_cases hw : dch w = 0
  · rw [hw]
    exact div_nonneg hC aZT.le
  · have ar3 : 0 < dch w := lt_of_le_of_ne (o82 w) (Ne.symm hw)
    apply (le_div_iff₀ aZT).mpr
    nlinarith
theorem v3u (v w : ι → H) (r : ι → ι → H)
    (G test : H) {ell B principal : ℝ} (aZT : 0 < ell) (hB : 0 ≤ B)
    (aCM : ell * dch w ^ 2 ≤ principal)
    (hr : ∀ i j, ‖r i j‖ ≤ B * ‖v i‖)
    (af3 : ‖test‖ ≤ dch w)
    (heq : principal + (∑ i, ∑ j, inner ℝ (r i j) (w j)) = inner ℝ G test)
    (i : ι) :
    ‖w i‖ ≤ (‖G‖ + (Fintype.card ι : ℝ) * B * (∑ j, ‖v j‖)) / ell := by
  apply (lBO w i).trans
  apply v3t w aZT (by positivity)
  have hc := v3s v w r hB hr
  have hright : inner ℝ G test ≤ ‖G‖ * dch w :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left af3 (norm_nonneg _))
  have mD := (neg_le_abs (∑ i, ∑ j, inner ℝ (r i j) (w j))).trans hc
  nlinarith
end v3r
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def cBo (a : E) (f : 𝓢(E, ℝ)) : 𝓢(E, ℝ) :=
  SchwartzMap.compSubConstCLM ℝ (-a) f
@[simp] theorem gCi (a : E) (f : 𝓢(E, ℝ)) (x : E) :
    cBo a f x = f (x + a) := by
  simp only [cBo, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
theorem v3v (a : E) (f : 𝓢(E, ℝ)) :
    (cBo a f).toLp 2 volume = bTu a (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(cBo a f).coeFn_toLp 2 volume,
    fRz a (f.toLp 2 volume),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (f.coeFn_toLp 2 volume)]
      with x hleft hright hf
  rw [hleft, hright, hf, gCi]
theorem v3w (a v : E) (f : 𝓢(E, ℝ)) :
    ∂_{v} (cBo a f) = cBo a (∂_{v} f) := by
  ext x
  have hfun : (cBo a f : E → ℝ) = fun y => f (y + a) := by
    funext y
    exact gCi a f y
  have hd : HasFDerivAt (fun y : E => f (y + a)) (fderiv ℝ f (x + a)) x := by
    convert! (f.hasFDerivAt (x + a)).comp x ((hasFDerivAt_id x).add_const a) using 1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv,
    gCi, SchwartzMap.lineDerivOp_apply_eq_fderiv]
def cuw (f : 𝓢(E, ℝ)) (v : E) (h : ℝ) : 𝓢(E, ℝ) :=
  h⁻¹ • (cBo (h • v) f - f)
@[simp] theorem jJv (f : 𝓢(E, ℝ)) (v : E) (h : ℝ) (x : E) :
    cuw f v h x = h⁻¹ * (f (x + h • v) - f x) := by
  simp only [cuw, SchwartzMap.smul_apply, SchwartzMap.sub_apply,
    gCi, smul_eq_mul]
theorem lBP (f : 𝓢(E, ℝ)) (v : E) (h : ℝ) :
    (cuw f v h).toLp 2 volume =
      a5I (f.toLp 2 volume) v h := by
  change SchwartzMap.toLpCLM ℝ ℝ 2 volume (h⁻¹ • (cBo (h • v) f - f)) = _
  rw [map_smul, map_sub]
  simp only [SchwartzMap.toLpCLM_apply, v3v, a5I]
theorem o84 (f : 𝓢(E, ℝ)) (v w : E) (h : ℝ) :
    ∂_{w} (cuw f v h) = cuw (∂_{w} f) v h := by
  simp only [cuw, LineDeriv.lineDerivOp_smul,
    sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
    v3w]
theorem o85 (u : ahl n) (v : E) (h : ℝ) :
    a5I u v h =ᵐ[volume] fun x => h⁻¹ * (u (x + h • v) - u x) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (bTu (h • v) u - u),
    Lp.coeFn_sub (bTu (h • v) u) u, fRz (h • v) u]
      with x hsmul hsub adx
  change (h⁻¹ • (bTu (h • v) u - u)) x = _
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, adx, smul_eq_mul]
theorem gtA (A : 𝓢(E, ℝ)) (u w : ahl n) :
    inner ℝ (axn A u) w = inner ℝ u (axn A w) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bqu A u, bqu A w] with x hu hw
  rw [hu, hw]
  simp only [Real.inner_apply]
  ring
theorem v3x (A : 𝓢(E, ℝ)) (u : ahl n) {B : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ B) : ‖axn A u‖ ≤ B * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bqu A u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
theorem v3y (A : 𝓢(E, ℝ)) (u : ahl n)
    (v : E) (h : ℝ) :
    a5I (axn A u) v h =
      axn (cBo (h • v) A) (a5I u v h) +
        axn (cuw A v h) u := by
  apply Lp.ext
  filter_upwards [o85 (axn A u) v h,
    bqu A u,
    (measurePreserving_add_right volume (h • v)).quasiMeasurePreserving.ae
      (bqu A u),
    Lp.coeFn_add (axn (cBo (h • v) A) (a5I u v h))
      (axn (cuw A v h) u),
    bqu (cBo (h • v) A) (a5I u v h),
    bqu (cuw A v h) u,
    o85 u v h] with x hleft hu v3z hadd fO kJ hquot
  rw [hleft, hu, v3z, hadd, Pi.add_apply, fO, kJ, hquot,
    gCi, jJv]
  ring
theorem v3A (A : 𝓢(E, ℝ)) (v : E)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖fderiv ℝ A x‖ ≤ B) (h : ℝ) (x : E) :
    ‖cuw A v h x‖ ≤ B * ‖v‖ := by
  by_cases hh : h = 0
  · simp only [hh, jJv, inv_zero, zero_mul, norm_zero]
    exact mul_nonneg hB (norm_nonneg _)
  have hd := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => A.differentiableAt) (fun y _ => hA y) (mem_univ x) (mem_univ (x + h • v))
  rw [jJv, norm_mul]
  calc
    _ ≤ ‖h⁻¹‖ * (B * ‖(x + h • v) - x‖) :=
      mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = B * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, ← mul_assoc, mul_comm |h|⁻¹ B, mul_assoc B,
        ← mul_assoc |h|⁻¹ |h|, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
theorem v3B (f : 𝓢(E, ℝ)) (v : E) (h k : ℝ) :
    ‖a5I (a5I (f.toLp 2 volume) v h) v k‖ ≤
      ‖a5I ((∂_{v} f).toLp 2 volume) v h‖ := by
  let q := cuw f v h
  have hD : MemLp (fun x => fderiv ℝ q x v) 2 volume := (∂_{v} q).memLp 2 volume
  have hbound := vWu v (q.smooth 1)
    (q.memLp 2 volume) hD k
  change ‖a5I (q.toLp 2 volume) v k‖ ≤ ‖(∂_{v} q).toLp 2 volume‖ at hbound
  simpa only [q, lBP, o84] using hbound
theorem v3C {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (S : α → 𝓢(E, ℝ))
    (U D : β → ahl n) (hU : Qq U) (hD : Qq D) (v : E)
    (hSU : ∀ a, U (e a) = (S a).toLp 2 volume)
    (hSD : ∀ a, D (e a) = (∂_{v} (S a)).toLp 2 volume)
    (z : β) (h k : ℝ) :
    ‖a5I (a5I (U z) v h) v k‖ ≤
      ‖a5I (D z) v h‖ := by
  apply vWx e he
    (fun y => a5I (U y) v h) (fun y => a5I (D y) v h)
    ((gBE v h).comp hU)
    ((gBE v h).comp hD) v ?_ z k
  intro a k
  rw [hSU, hSD]
  exact v3B (S a) v h k
def d9Y (u : ahl n) (v : E) (h : ℝ) : ahl n :=
  -(a5I (a5I u v h) v (-h))
def dC4 (f : 𝓢(E, ℝ)) (v : E) (h : ℝ) : 𝓢(E, ℝ) :=
  -(cuw (cuw f v h) v (-h))
theorem v3D (f : 𝓢(E, ℝ)) (v : E) (h : ℝ) :
    (dC4 f v h).toLp 2 volume = d9Y (f.toLp 2 volume) v h := by
  change SchwartzMap.toLpCLM ℝ ℝ 2 volume (-_) = _
  rw [map_neg]
  simp only [SchwartzMap.toLpCLM_apply, lBP, d9Y]
theorem v3E (f : 𝓢(E, ℝ)) (v w : E) (h : ℝ) :
    ∂_{w} (dC4 f v h) = dC4 (∂_{w} f) v h := by
  simp only [dC4, LineDeriv.lineDerivOp_neg,
    o84]
theorem o86 (v : E) (h : ℝ) :
    Qq (fun u : ahl n => d9Y u v h) :=
  ((gBE v (-h)).comp (gBE v h)).neg
theorem jJw (f : 𝓢(E, ℝ)) (v : E) (h : ℝ)
    {K : Set E} (hK : tsupport f ⊆ K) {r : ℝ} (hr : ‖h • v‖ ≤ r) :
    tsupport (cuw f v h) ⊆ cthickening r K := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_cases guh : x + h • v ∈ tsupport f
  · apply mem_cthickening_of_dist_le x (x + h • v) r K (hK guh)
    simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg] using hr
  by_cases hxf : x ∈ tsupport f
  · exact self_subset_cthickening K (hK hxf)
  · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
    have hshift : f (x + h • v) = 0 := image_eq_zero_of_notMem_tsupport guh
    exact False.elim (hx (by simp only [jJv, hzero, hshift,
      sub_self, mul_zero]))
theorem o87 (f : 𝓢(E, ℝ))
    (hf : Qu f) (v : E) (h : ℝ) :
    Qu (cuw f v h) :=
  (hf.cthickening (r := ‖h • v‖)).of_isClosed_subset (isClosed_tsupport _)
    (jJw f v h Subset.rfl le_rfl)
theorem vX5 (f : 𝓢(E, ℝ))
    (hf : Qu f) (v : E) (h : ℝ) : Qu (dC4 f v h) :=
  (o87 _
    (o87 f hf v h) v (-h)).neg
theorem vX6 (f : 𝓢(E, ℝ)) (v : E) (h : ℝ)
    {K : Set E} (hK : tsupport f ⊆ K) {r : ℝ} (hr : 0 ≤ r) (hh : ‖h • v‖ ≤ r) :
    tsupport (dC4 f v h) ⊆ cthickening (r + r) K := by
  have ime : ‖(-h) • v‖ ≤ r := by simpa only [neg_smul, norm_neg] using hh
  have fO := jJw f v h hK hh
  have kJ := jJw
    (cuw f v h) v (-h) fO ime
  change tsupport (-(cuw (cuw f v h) v (-h)
    : E → ℝ)) ⊆ _
  rw [tsupport_neg]
  exact kJ.trans (cthickening_cthickening_subset hr hr K)
theorem v3F {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (S : α → 𝓢(E, ℝ))
    (U : β → ahl n) (D : Fin n → β → ahl n)
    (hU : Qq U) (hD : ∀ j, Qq (D j))
    (hSU : ∀ a, U (e a) = (S a).toLp 2 volume)
    (hSD : ∀ j a, D j (e a) = (∂_{EuclideanSpace.single j (1 : ℝ)} (S a)).toLp 2 volume)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) (V : Fin n → ahl n) (G : ahl n)
    (v : E) (h : ℝ)
    (aaj : ∀ a,
      (∑ i, ∑ j, inner ℝ (axn (A i j) (V i))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} (dC4 (S a) v h)).toLp 2 volume)) =
        inner ℝ G ((dC4 (S a) v h).toLp 2 volume))
    (z : β) :
    (∑ i, ∑ j, inner ℝ (a5I (axn (A i j) (V i)) v h)
      (a5I (D j z) v h)) = inner ℝ G (d9Y (U z) v h) := by
  have heq :
      (fun y : β => ∑ i, ∑ j, inner ℝ (axn (A i j) (V i))
        (d9Y (D j y) v h)) =
      (fun y : β => inner ℝ G (d9Y (U y) v h)) := by
    apply he.equalizer
    · apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact continuous_const.inner ((o86 v h).comp (hD j))
    · exact continuous_const.inner ((o86 v h).comp hU)
    · funext a
      simpa only [Function.comp_apply, hSU, hSD, v3E,
        v3D] using aaj a
  have h := congrFun heq z
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [vWt]
  simp only [d9Y, inner_neg_right]
theorem v3G (A f q : 𝓢(E, ℝ)) :
    inner ℝ (axn A (f.toLp 2 volume)) (q.toLp 2 volume) =
      ∫ x, A x * f x * q x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bqu A (f.toLp 2 volume),
    f.coeFn_toLp 2 volume, q.coeFn_toLp 2 volume] with x hm hf hq
  rw [hm, hf, hq]
  simp only [Real.inner_apply]
theorem v3H (A f q : 𝓢(E, ℝ)) :
    Integrable (fun x => A x * f x * q x) volume := by
  apply ((Lp.memLp (axn A (f.toLp 2 volume))).integrable_mul
    (q.memLp 2 volume)).congr
  filter_upwards [bqu A (f.toLp 2 volume),
    f.coeFn_toLp 2 volume] with x hm hf
  simpa only [Pi.mul_apply, hm, hf]
theorem v3I (A : Fin n → Fin n → 𝓢(E, ℝ))
    (w : Fin n → 𝓢(E, ℝ)) (ell : ℝ)
    (hpoint : ∀ x, ell * (∑ i, (w i x) ^ 2) ≤
      ∑ i, ∑ j, A i j x * w i x * w j x) :
    ell * (∑ i, ‖(w i).toLp 2 volume‖ ^ 2) ≤
      ∑ i, ∑ j, inner ℝ (axn (A i j) ((w i).toLp 2 volume))
        ((w j).toLp 2 volume) := by
  have hsq (i : Fin n) : Integrable (fun x => (w i x) ^ 2) volume :=
    ((w i).memLp 2 volume).integrable_sq
  have htr (i j : Fin n) := v3H (A i j) (w i) (w j)
  have hmono := integral_mono
    ((integrable_finsetSum Finset.univ (fun i _ => hsq i)).const_mul ell)
    (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => htr i j))) hpoint
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hsq i),
    integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => htr i j))] at hmono
  simp_rw [integral_finsetSum Finset.univ (fun j _ => htr _ j),
    ← v3G, ← eqI ((w _).memLp 2 volume)] at hmono
  exact hmono
theorem vXV {c : ℝ} (hc : 0 < c)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ ξ : Fin n → ℝ, c * ‖ξ‖ ^ 2 ≤ anS.quadratic A ξ)
    (ξ : Fin n → ℝ) :
    (c / ((n : ℝ) + 1)) * (∑ i, ξ i ^ 2) ≤ anS.quadratic A ξ := by
  have hsum : (∑ i, ξ i ^ 2) ≤ (n : ℝ) * ‖ξ‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm ξ i)
      _ = _ := by simp
  have hn : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ (c / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by nlinarith [sq_nonneg ‖ξ‖]))
        (div_nonneg hc.le hn.le)
    _ = c * ‖ξ‖ ^ 2 := by field_simp
    _ ≤ _ := hA ξ
theorem v3J (A : Fin n → Fin n → 𝓢(E, ℝ))
    (f : 𝓢(E, ℝ)) {K : Set E} (hfK : tsupport f ⊆ K)
    {r ell : ℝ} (hr : 0 ≤ r) (v : E) (h : ℝ) (hh : ‖h • v‖ ≤ r)
    (hell : ∀ x ∈ cthickening (r + r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j) :
    ell * (∑ i : Fin n,
      ‖a5I ((∂_{EuclideanSpace.single i (1 : ℝ)} f).toLp 2 volume) v h‖ ^ 2) ≤
      ∑ i, ∑ j,
        inner ℝ
          (axn (cBo (h • v) (A i j))
            (a5I ((∂_{EuclideanSpace.single i (1 : ℝ)} f).toLp 2 volume) v h))
          (a5I ((∂_{EuclideanSpace.single j (1 : ℝ)} f).toLp 2 volume) v h) := by
  let w : Fin n → 𝓢(E, ℝ) := fun i =>
    cuw (∂_{EuclideanSpace.single i (1 : ℝ)} f) v h
  have hw (i : Fin n) : tsupport (w i) ⊆ cthickening r K :=
    jJw _ v h
      ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hfK) hh
  have hpoint (x : E) : ell * (∑ i, (w i x) ^ 2) ≤
      ∑ i, ∑ j, cBo (h • v) (A i j) x * w i x * w j x := by
    by_cases hx : x ∈ cthickening r K
    · have hshift : x + h • v ∈ cthickening (r + r) K := by
        apply cthickening_cthickening_subset hr hr K
        apply mem_cthickening_of_dist_le (x + h • v) x r (cthickening r K) hx
        simpa only [dist_eq_norm, add_sub_cancel_left] using hh
      simpa only [gCi] using hell (x + h • v) hshift (fun i => w i x)
    · have hzero (i : Fin n) : w i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem => hx (hw i hmem))
      simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero, le_refl]
  simpa only [w, lBP] using
    v3I (fun i j => cBo (h • v) (A i j)) w ell hpoint
theorem v3K {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (S : α → 𝓢(E, ℝ))
    (D : Fin n → β → ahl n) (hD : ∀ i, Qq (D i))
    (hSD : ∀ i a, D i (e a) = (∂_{EuclideanSpace.single i (1 : ℝ)} (S a)).toLp 2 volume)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {K : Set E} (hSK : ∀ a, tsupport (S a) ⊆ K)
    {r ell : ℝ} (hr : 0 ≤ r) (v : E) (h : ℝ) (hh : ‖h • v‖ ≤ r)
    (hell : ∀ x ∈ cthickening (r + r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (z : β) :
    ell * (∑ i, ‖a5I (D i z) v h‖ ^ 2) ≤
      ∑ i, ∑ j,
        inner ℝ
          (axn (cBo (h • v) (A i j))
            (a5I (D i z) v h))
          (a5I (D j z) v h) := by
  have hQ (i : Fin n) : Qq (fun y : β => a5I (D i y) v h) :=
    (gBE v h).comp (hD i)
  apply he.induction_on (p := fun y =>
    ell * (∑ i, ‖a5I (D i y) v h‖ ^ 2) ≤
      ∑ i, ∑ j, inner ℝ
        (axn (cBo (h • v) (A i j))
          (a5I (D i y) v h))
        (a5I (D j y) v h)) z
  · apply isClosed_le
    · apply continuous_const.mul
      apply continuous_finset_sum
      intro i _
      exact (hQ i).norm.pow 2
    · apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact ((axn (cBo (h • v) (A i j))).continuous.comp
        (hQ i)).inner (hQ j)
  · intro a
    simpa only [hSD] using v3J A (S a) (hSK a) hr v h hh hell
theorem vXC (A : Fin n → Fin n → 𝓢(E, ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B := by
  let C : Fin n → Fin n → ℝ := fun i j =>
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ E ℝ (A i j))
  have hC (i j : Fin n) : 0 ≤ C i j := apply_nonneg _ _
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => hC i j)), ?_⟩
  intro i j x
  have fO : ‖fderiv ℝ (A i j) x‖ ≤ C i j :=
    (SchwartzMap.fderivCLM ℝ E ℝ (A i j)).norm_le_seminorm ℝ x
  exact fO.trans ((Finset.single_le_sum (fun k _ => hC i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hC k l))
      (Finset.mem_univ i)))
theorem v3L {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (S : α → 𝓢(E, ℝ))
    (U : β → ahl n) (D : Fin n → β → ahl n)
    (hU : Qq U) (hD : ∀ j, Qq (D j))
    (hSU : ∀ a, U (e a) = (S a).toLp 2 volume)
    (hSD : ∀ j a, D j (e a) = (∂_{EuclideanSpace.single j (1 : ℝ)} (S a)).toLp 2 volume)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {K : Set E} (hSK : ∀ a, tsupport (S a) ⊆ K)
    {r ell B : ℝ} (hr : 0 ≤ r) (aZT : 0 < ell) (hB : 0 ≤ B)
    (hell : ∀ x ∈ cthickening (r + r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAB : ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B)
    (G : ahl n) (z : β) (k : Fin n) (h : ℝ)
    (hh : ‖h • EuclideanSpace.single k (1 : ℝ)‖ ≤ r)
    (aaj : ∀ a,
      (∑ i, ∑ j, inner ℝ (axn (A i j) (D i z))
        ((∂_{EuclideanSpace.single j (1 : ℝ)}
          (dC4 (S a) (EuclideanSpace.single k (1 : ℝ)) h)).toLp 2 volume)) =
        inner ℝ G ((dC4 (S a) (EuclideanSpace.single k (1 : ℝ)) h).toLp 2 volume))
    (i : Fin n) :
    ‖a5I (D i z) (EuclideanSpace.single k (1 : ℝ)) h‖ ≤
      (‖G‖ + (n : ℝ) * B * (∑ j, ‖D j z‖)) / ell := by
  let v : E := EuclideanSpace.single k (1 : ℝ)
  let w : Fin n → ahl n := fun j => a5I (D j z) v h
  let R : Fin n → Fin n → ahl n := fun i j =>
    axn (cuw (A i j) v h) (D i z)
  let principal : ℝ := ∑ i, ∑ j,
    inner ℝ (axn (cBo (h • v) (A i j)) (w i)) (w j)
  have hv : ‖v‖ = 1 := by simp [v]
  have aCM : ell * dch w ^ 2 ≤ principal := by
    rw [o83]
    exact v3K e he S D hD hSD A hSK hr v h hh hell z
  have hR (i j : Fin n) : ‖R i j‖ ≤ B * ‖D i z‖ := by
    apply v3x
    intro x
    simpa only [hv, mul_one] using
      v3A (A i j) v hB (hAB i j) h x
  have af3 : ‖d9Y (U z) v h‖ ≤ dch w := by
    rw [d9Y, norm_neg]
    exact (v3C e he S U (D k) hU (hD k) v hSU
      (hSD k) z h (-h)).trans (lBO w k)
  have heq : principal + (∑ i, ∑ j, inner ℝ (R i j) (w j)) =
      inner ℝ G (d9Y (U z) v h) := by
    have v3M := v3F e he S U D hU hD hSU hSD A
      (fun i => D i z) G v h aaj z
    simpa only [v3y, inner_add_left,
      Finset.sum_add_distrib, principal, R, w] using v3M
  simpa only [Fintype.card_fin, w] using
    v3u (fun j => D j z) w R G (d9Y (U z) v h)
      aZT hB aCM hR af3 heq i
theorem vX4
    {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (S : α → 𝓢(E, ℝ))
    (U : β → ahl n) (D : Fin n → β → ahl n)
    (hU : Qq U) (hD : ∀ j, Qq (D j))
    (hSU : ∀ a, U (e a) = (S a).toLp 2 volume)
    (hSD : ∀ j a,
      D j (e a) = (∂_{EuclideanSpace.single j (1 : ℝ)} (S a)).toLp 2 volume)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {K : Set E} (hSK : ∀ a, tsupport (S a) ⊆ K)
    {r ell B : ℝ} (hr : 0 < r) (aZT : 0 < ell) (hB : 0 ≤ B)
    (hell : ∀ x ∈ cthickening (r + r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAB : ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B)
    (G : ahl n) (z : β) (hL1 : ∀ i, Integrable (D i z : E → ℝ) volume)
    (aaj : ∀ k h, ‖h • EuclideanSpace.single k (1 : ℝ)‖ ≤ r → ∀ a,
      (∑ i, ∑ j, inner ℝ (axn (A i j) (D i z))
        ((∂_{EuclideanSpace.single j (1 : ℝ)}
          (dC4 (S a) (EuclideanSpace.single k (1 : ℝ)) h)).toLp 2 volume)) =
        inner ℝ G
          ((dC4 (S a) (EuclideanSpace.single k (1 : ℝ)) h).toLp 2 volume)) :
    ∃ W : Fin n → Fin n → ahl n, ∀ i k,
      ‖W i k‖ ≤ (‖G‖ + (n : ℝ) * B * (∑ j, ‖D j z‖)) / ell ∧
        ∀ φ : 𝓢(E, ℝ),
          inner ℝ (W i k) (φ.toLp 2 volume) =
            -(∫ x, D i z x * fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ))) := by
  have hbound (i k : Fin n) : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖a5I (D i z) (EuclideanSpace.single k (1 : ℝ)) h‖ ≤
        (‖G‖ + (n : ℝ) * B * (∑ j, ‖D j z‖)) / ell := by
    have iJ : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ball (0 : ℝ) r :=
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hr)
    filter_upwards [iJ] with h hh
    have habs : ‖h‖ < r := by simpa only [mem_ball, dist_zero_right] using hh
    have cQ : ‖h • EuclideanSpace.single k (1 : ℝ)‖ ≤ r := by
      simpa only [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one] using habs.le
    exact v3L e he S U D hU hD hSU hSD A hSK
      hr.le aZT hB hell hAB G z k h cQ (aaj k h cQ) i
  choose W hW using fun i k =>
    vWE
      (D i z) (hL1 i) k (hbound i k)
  exact ⟨W, hW⟩
end PoincareMT.fJC
end
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle BigOperators Topology Matrix.Norms.Elementwise
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ}
private theorem o8Q :
    Qy ℝ ∞ (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) := by
  have h : Qy ℝ ∞ (fun A : Fin n → Fin n → ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A (σ i) i) := by
    fun_prop
  convert h using 1
  funext A
  exact Matrix.det_apply' (Matrix.of A)
private theorem v23 (i j : Fin n) :
    Qy ℝ ∞ (fun A : Fin n → Fin n → ℝ => (Matrix.of A).adjugate i j) := by
  have hrow : Qy ℝ ∞ (fun A : Fin n → Fin n → ℝ =>
      fun r c => (Matrix.of A).updateRow j (Pi.single i 1) r c) := by
    apply contDiff_pi.mpr
    intro r
    apply contDiff_pi.mpr
    intro c
    by_cases hr : r = j
    · subst r
      simpa [Matrix.updateRow_apply] using
        (contDiff_const : Qy ℝ ∞
          (fun _ : (Fin n → Fin n → ℝ) => ((Pi.single i (1 : ℝ) : Fin n → ℝ) c)))
    · simp only [Matrix.updateRow_apply, hr, if_false, Matrix.of_apply]
      fun_prop
  have h := (o8Q (n := n)).comp hrow
  convert h using 1
  funext A
  simp only [Function.comp_apply, Matrix.adjugate_apply] <;> rfl
theorem fRs (A : Fin n → Fin n → ℝ)
    (hdet : (Matrix.of A).det ≠ 0) :
    Qt ℝ ∞ c1J A := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have h := ((o8Q (n := n)).contDiffAt.inv hdet).mul
    (v23 i j).contDiffAt
  have heq : (fun Q : Fin n → Fin n → ℝ => c1J Q i j) =
      (fun Q => (Matrix.of Q).det⁻¹ * (Matrix.of Q).adjugate i j) := by
    funext Q
    simp only [v24, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact h
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem imc {ι : Type*}
    (f : ι → M → ℝ) {x : M}
    (hf : ∀ a, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f a) x) (s : Finset ι) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contMDiffAt_const (c := (0 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
private theorem o8R {ι : Type*}
    (f : ι → M → ℝ) {x : M}
    (hf : ∀ a, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f a) x)
    (s : Finset ι) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => ∑ a ∈ s, f a y) x v =
      ∑ a ∈ s, mvfderiv (𝓡 n) (f a) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [mvfderiv_fun_add ((hf a).mdifferentiableAt (by simp))
        ((imc f hf s).mdifferentiableAt (by simp)),
        ContinuousLinearMap.add_apply, ih]
theorem lBJ (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (hF : ∀ a, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0) (i j : Fin n) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (aq6 g F y).value⁻¹ i j) x := by
  have hG := gBV g F hF
  have hI : Ql (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun y => c1J (fun a b => (aq6 g F y).value a b)) x := by
    have hc : Ql 𝓘(ℝ, Fin n → Fin n → ℝ)
        𝓘(ℝ, Fin n → Fin n → ℝ) ∞ c1J
        (fun a b => (aq6 g F x).value a b) :=
      (fRs _ hdet).contMDiffAt
    exact hc.comp (f := fun y a b => (aq6 g F y).value a b) x hG
  exact contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hI i) j
theorem gCh (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (hF : ∀ a, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0) (k i j : Fin n) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => bI8 (aq6 g F y) k i j) x := by
  have fO := jIZ g F hF
  have hterm (l : Fin n) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (aq6 g F y).value⁻¹ k l *
        ((aq6 g F y).first i l j +
          (aq6 g F y).first j l i - (aq6 g F y).first l i j)) x :=
    (lBJ g F hF hdet k l).smul
      (((fO i l j).add (fO j l i)).sub (fO l i j))
  have kF : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 2 : ℝ)) x :=
    contMDiffAt_const
  exact kF.smul (imc _ hterm Finset.univ)
theorem o8A (g background : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (hF : ∀ a, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0)
    (dcg : (aq6 background F x).value.det ≠ 0) (k : Fin n) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => cSg (aq6 background F y) (aq6 g F y) k) x := by
  apply imc
  intro a
  apply imc
  intro b
  exact (lBJ g F hF hdet a b).smul
    ((gCh g F hF hdet k a b).sub
      (gCh background F hF dcg k a b))
theorem o8B (g background : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (hF : ∀ a, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0)
    (dcg : (aq6 background F x).value.det ≠ 0) (a k : Fin n) :
    mvfderiv (𝓡 n)
      (fun y => cSg (aq6 background F y) (aq6 g F y) k)
      x (F a x) =
        dcc (aq6 background F x) (aq6 g F x) a k := by
  let q := fun y => aq6 g F y
  let r := fun y => aq6 background F y
  let C := fun u v y => bI8 (q y) k u v - bI8 (r y) k u v
  have hI (u v : Fin n) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (q y).value⁻¹ u v) x :=
    lBJ g F hF hdet u v
  have hC (u v : Fin n) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C u v) x :=
    (gCh g F hF hdet k u v).sub
      (gCh background F hF dcg k u v)
  have hterm (u v : Fin n) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (q y).value⁻¹ u v * C u v y) x := (hI u v).smul (hC u v)
  have hsum (u : Fin n) : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ v, (q y).value⁻¹ u v * C u v y) x :=
    imc _ (hterm u) Finset.univ
  have v25 (u v : Fin n) :
      mvfderiv (𝓡 n) (fun y => (q y).value⁻¹ u v) x (F a x) =
        doY (q x) a u v :=
    lBa (fun y => (aq6 g F y).value)
      ((gBV g F hF).of_le (by simp)) hdet (F a x) u v
  have d7v (u v : Fin n) : mvfderiv (𝓡 n) (C u v) x (F a x) =
      cBl (q x) a k u v - cBl (r x) a k u v := by
    change mvfderiv (𝓡 n)
      ((fun y => bI8 (aq6 g F y) k u v) -
        (fun y => bI8 (aq6 background F y) k u v)) x (F a x) = _
    rw [mvfderiv_sub
      ((gCh g F hF hdet k u v).mdifferentiableAt (by simp))
      ((gCh background F hF dcg k u v).mdifferentiableAt (by simp)),
      ContinuousLinearMap.sub_apply,
      jI2 g F hF hdet a k u v,
      jI2 background F hF dcg a k u v]
  change mvfderiv (𝓡 n) (fun y => ∑ u, ∑ v, (q y).value⁻¹ u v * C u v y)
      x (F a x) = _
  rw [o8R _ hsum Finset.univ (F a x)]
  unfold dcc
  apply Finset.sum_congr rfl
  intro u _
  rw [o8R _ (hterm u) Finset.univ (F a x)]
  apply Finset.sum_congr rfl
  intro v _
  rw [mvfderiv_fun_mul ((hI u v).mdifferentiableAt (by simp))
    ((hC u v).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, v25, d7v]
  dsimp only [C, q, r]
  ring
theorem jJo
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (x : M) :
    Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (btI D B)) x := by
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hF (a : Fin n) := (aXO x a).contMDiffAt
    ((chartAt E x).open_source.mem_nhds hx)
  have hdet : (aq6 g (oX x) x).value.det ≠ 0 :=
    ne_of_gt (euQ g (oX x) x
      (boQ x x hx) (bMh x x hx)).det_pos
  have dcg : (aq6 background (oX x) x).value.det ≠ 0 :=
    ne_of_gt (euQ background (oX x) x
      (boQ x x hx) (bMh x x hx)).det_pos
  have hsum : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (fun y => ∑ k, cSg (aq6 background (oX x) y)
        (aq6 g (oX x) y) k • oX x k y)) x :=
    ContMDiffAt.sum_section fun k _ =>
      (o8A g background (oX x) hF hdet dcg k).smul_section (hF k)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
  exact congrArg (fun v : Qb (𝓡 n) y => Bundle.TotalSpace.mk' E y v)
    (o8m D B x hy)
theorem vVx
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) :
    Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (btI D B)) :=
  jJo D B
end PoincareMT.anS
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section
namespace PoincareMT.anS
variable {n : ℕ}
abbrev db9 (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℝ × (Fin n → Matrix (Fin n) (Fin n) ℝ)
abbrev cBk (n : ℕ) := Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ
def fRN (p : db9 n) (Q : cBk n) : aSg (n := n) :=
  (p.1, p.2, Q)
def do1 (background : boS (n := n))
    (p : db9 n) : Matrix (Fin n) (Fin n) ℝ :=
  d9R background (fRN p 0)
def bPN (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : cBk n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ a, ∑ b, A a b * Q a b i j
theorem o8U (A B : Matrix (Fin n) (Fin n) ℝ)
    (Q : cBk n) :
    bPN (A - B) Q = bPN A Q - bPN B Q := by
  ext i j
  simp only [bPN, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem lBM (A : Matrix (Fin n) (Fin n) ℝ)
    (Q S : cBk n) :
    bPN A (Q + S) = bPN A Q + bPN A S := by
  ext i j
  simp only [bPN, Pi.add_apply, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]
theorem v3i (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : cBk n) :
    ‖bPN A Q‖ ≤ (n : ℝ) ^ 2 * ‖A‖ * ‖Q‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have hterm (a b : Fin n) : ‖A a b * Q a b i j‖ ≤ ‖A‖ * ‖Q‖ := by
    rw [norm_mul]
    have hQ : ‖Q a b i j‖ ≤ ‖Q‖ :=
      (Matrix.norm_entry_le_entrywise_sup_norm (Q a b)).trans
        ((norm_le_pi_norm (Q a) b).trans (norm_le_pi_norm Q a))
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) hQ
      (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖A a b * Q a b i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, ‖A‖ * ‖Q‖ :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hterm a b))
    _ = _ := by simp [pow_two, mul_assoc]
def lB2 (background : boS (n := n))
    (p : db9 n) (Q : cBk n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d9R background (fRN p Q) i j -
    bPN background.value⁻¹ Q i j
theorem v3d (background : boS (n := n))
    (p : db9 n) (Q : cBk n) (hp : p.1.PosDef)
    (hQm : ∀ a b i j, Q a b i j = Q a b j i)
    (hQd : ∀ a b i j, Q a b i j = Q b a i j) :
    lB2 background p Q =
      bPN (p.1⁻¹ - background.value⁻¹) Q + do1 background p := by
  have hG : p.1.IsSymm := by
    simpa only [Matrix.isHermitian_iff_isSymm] using hp.isHermitian
  ext i j
  have hsource : d9R background (fRN p Q) i j =
      bPN p.1⁻¹ Q i j + do1 background p i j :=
    v5l background (bXq (fRN p Q))
      hG (p.1.isUnit_iff_isUnit_det.mp hp.isUnit).ne_zero hQm hQd i j
  change d9R background (fRN p Q) i j -
      bPN background.value⁻¹ Q i j = _
  rw [o8U, Matrix.add_apply, Matrix.sub_apply, hsource]
  ring
def cgV (background : boS (n := n)) : db9 n :=
  (background.value, background.first)
def ilJ (background : boS (n := n))
    (dp : db9 n) (DQ : cBk n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d9R background
    (fRN (cgV background + dp) (background.second + DQ)) i j -
      bPN background.value⁻¹ DQ i j
theorem v3c (background : boS (n := n))
    (dp : db9 n) (DQ : cBk n) :
    ilJ background dp DQ =
      lB2 background (cgV background + dp)
        (background.second + DQ) + bPN background.value⁻¹ background.second := by
  ext i j
  simp only [ilJ, lB2,
    lBM, Matrix.add_apply]
  ring
section v5m
end v5m
end PoincareMT.anS
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem vNN
    {n dH dA dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x
    letI : MeasurableSpace V := borel _
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (qH : FH ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
      (qA : FA ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
      (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
      (s : Finset M) (φ : M → V → ℝ),
      (∀ a ∈ s, ContDiff ℝ ∞ (φ a) ∧ HasCompactSupport (φ a) ∧
        tsupport (φ a) ⊆ (chartAt V a).target) →
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J'),
        F.metric 0 = F'.metric 0 →
        ∀ (R R' : (t : ℝ) → (x : M) → BS x),
          (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
          (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
          ∀ (K : Set ℝ), IsCompact K → K ⊆ J ∩ J' →
            let c := chartAt V
            let eH := trivializationAt FH BH
            let eA := trivializationAt FA BA
            let eS := trivializationAt FS BS
            let H : (t : ℝ) → (x : M) → BH x :=
              fun t x => (F.metric t).inner x - (F'.metric t).inner x
            let A : (t : ℝ) → (x : M) → BA x := fun t x =>
              CovariantDerivative.difference
                (F.connection t).connection (F'.connection t).connection x
            let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
            let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
              qH ((eH a) (TotalSpace.mk' FH
                ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
            let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
              qA ((eA a) (TotalSpace.mk' FA
                ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
            let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
              qS ((eS a) (TotalSpace.mk' FS
                ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
            let density : M → ℝ × V → ℝ := fun a p =>
              (∑ i : Fin dH, (fH a i p) ^ 2) +
                (∑ i : Fin dA, (fA a i p) ^ 2) +
                (∑ i : Fin dS, (fS a i p) ^ 2)
            ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ interior K,
              (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * fA a i (t, z) *
                fderiv ℝ (fA a i) (t, z) (1, 0)) ≤
                  ε * (∑ a ∈ s, ∑ i, ∫ z, φ a z ^ 2 * ∑ j : Fin n,
                    (fderiv ℝ (fun y => fS a i (t, y)) z
                      (EuclideanSpace.single j 1)) ^ 2) +
                  (C / ε + C) * (∑ a ∈ s, ∫ z in tsupport (φ a), density a (t, z)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FA := V →L[ℝ] V →L[ℝ] V
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] ℝ
  let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x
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
  let : MeasurableSpace V := borel _
  let : BorelSpace V := ⟨rfl⟩
  classical
  dsimp only
  intro qH qA qS s φ hφ J J' F F' oC R R' hR hR' K hK hKsub
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eA := trivializationAt FA BA
  let eS := trivializationAt FS BS
  let H : (t : ℝ) → (x : M) → BH x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let A : (t : ℝ) → (x : M) → BA x := fun t x =>
    CovariantDerivative.difference (F.connection t).connection (F'.connection t).connection x
  let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
  let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
    qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
  let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
    qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
  let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
    qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
  let density := fun (a : M) (p : ℝ × V) =>
    (∑ i, fH a i p ^ 2) + (∑ i, fA a i p ^ 2) + (∑ i, fS a i p ^ 2)
  obtain ⟨C0, hC0, hpoint⟩ := vNO
    qH qA qS s (fun a => tsupport (φ a))
    (fun a ha => ⟨(hφ a ha).2.1, (hφ a ha).2.2⟩)
    J J' F F' oC R R' hR hR' K hK hKsub
  have hbound (a : M) (ha : a ∈ s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ tsupport (φ a), φ a z ^ 2 ≤ B := by
    obtain ⟨B, hB⟩ := (hφ a ha).2.1.exists_bound_of_continuousOn
      ((hφ a ha).1.continuous.pow 2).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun z hz =>
      (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))⟩
  let bound := fun a : M => if ha : a ∈ s then Classical.choose (hbound a ha) else 0
  have hb (a : M) (ha : a ∈ s) :
      0 ≤ bound a ∧ ∀ z ∈ tsupport (φ a), φ a z ^ 2 ≤ bound a := by
    dsimp only [bound]
    rw [dif_pos ha]
    exact Classical.choose_spec (hbound a ha)
  let B : ℝ := ∑ a ∈ s, bound a
  have hB : 0 ≤ B := Finset.sum_nonneg (fun a ha => (hb a ha).1)
  have a34 (a : M) (ha : a ∈ s) (z : V) (hz : z ∈ tsupport (φ a)) :
      φ a z ^ 2 ≤ B := (hb a ha).2 z hz |>.trans
    (Finset.single_le_sum (fun a ha => (hb a ha).1) ha)
  refine ⟨C0 * B, mul_nonneg hC0 hB, ?_⟩
  intro ε hε t ht
  have htJ : t ∈ J ∩ J' := hKsub (interior_subset ht)
  have htI : t ∈ interior (J ∩ J') := interior_mono hKsub ht
  obtain ⟨R0, hR0, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R1, hR1, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R0 = R := by
    funext r x
    ext u v w
    exact (hR0 r x u v w).trans (hR r x u v w).symm
  have dCQ : R1 = R' := by
    funext r x
    ext u v w
    exact (hR1 r x u v w).trans (hR' r x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
  have eRg := fQZ hF hF' F.connection F'.connection
  change (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * fA a i (t, z) *
      fderiv ℝ (fA a i) (t, z) (1, 0)) ≤
    ε * (∑ a ∈ s, ∑ i, ∫ z, φ a z ^ 2 * ∑ j : Fin n,
      (fderiv ℝ (fun y => fS a i (t, y)) z (EuclideanSpace.single j 1)) ^ 2) +
    (C0 * B / ε + C0 * B) * (∑ a ∈ s, ∫ z in tsupport (φ a), density a (t, z))
  rw [Finset.mul_sum s _ ε, Finset.mul_sum s _ (C0 * B / ε + C0 * B),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have bfD : (c a).source ⊆ (eH a).baseSet := by
    simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, mem_univ x⟩
  have aM6 : (c a).source ⊆ (eA a).baseSet := by
    simp only [c, eA, V, FA, BA, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx⟩
  have btG : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx, hx⟩
  have gAT : ContDiffOn ℝ ∞
      (fun p : ℝ × V => qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
        (H p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
    have h1 := bvS (E := BH) qH
      (fun r x => (F.metric r).inner x) hF a bfD
    have h2 := bvS (E := BH) qH
      (fun r x => (F'.metric r).inner x) hF' a bfD
    apply (h1.sub h2).congr
    intro p hp
    have hx := bfD ((c a).map_target hp.2)
    change qH ((eH a) (TotalSpace.mk' FH _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _ hx, map_sub, map_sub]
    rfl
  have dSd := bvS (E := BA) qA A eRg a aM6
  have etA : ContDiffOn ℝ ∞
      (fun p : ℝ × V => qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
        (S p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
    have h1 := bvS (E := BS) (J := J ∩ J') qS R
      (b6h.mono (Set.prod_mono inter_subset_left subset_rfl)) a btG
    have h2 := bvS (E := BS) (J := J ∩ J') qS R'
      (bXj.mono (Set.prod_mono inter_subset_right subset_rfl)) a btG
    apply (h1.sub h2).congr
    intro p hp
    have hx := btG ((c a).map_target hp.2)
    change qS ((eS a) (TotalSpace.mk' FS _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _ hx, map_sub, map_sub]
    rfl
  have hH (i : Fin dH) : ContDiffOn ℝ ∞ (fun z => fH a i (t, z)) (c a).target := by
    simpa only [fH, Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn gAT).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨htJ, hz⟩)
  have hA (i : Fin dA) : ContDiffOn ℝ ∞ (fA a i)
      (interior (J ∩ J') ×ˢ (c a).target) := by
    simpa only [fA, eA, c, Function.comp_def, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn dSd).mono
      (Set.prod_mono interior_subset subset_rfl)
  have hAs (i : Fin dA) : ContDiffOn ℝ ∞ (fun z => fA a i (t, z)) (c a).target :=
    (hA i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨htI, hz⟩)
  have hS (i : Fin dS) : ContDiffOn ℝ ∞ (fun z => fS a i (t, z)) (c a).target := by
    simpa only [fS, Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn etA).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨htJ, hz⟩)
  have hAt (i : Fin dA) : ContinuousOn
      (fun z => fderiv ℝ (fA a i) (t, z) (1, 0)) (c a).target :=
    (((hA i).continuousOn_fderiv_of_isOpen
      (isOpen_interior.prod (c a).open_target) (by simp)).clm_apply continuousOn_const).comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨htI, hz⟩)
  have hSd (i : Fin dS) (j : Fin n) : ContinuousOn
      (fun z => fderiv ℝ (fun y => fS a i (t, y)) z
        (EuclideanSpace.single j 1)) (c a).target :=
    ((hS i).continuousOn_fderiv_of_isOpen (c a).open_target (by simp)).clm_apply
      continuousOn_const
  have hdc : ContinuousOn (fun z => density a (t, z)) (c a).target :=
    ((continuousOn_finsetSum _ (fun i _ => (hH i).continuousOn.pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (hAs i).continuousOn.pow 2))).add
      (continuousOn_finsetSum _ (fun i _ => (hS i).continuousOn.pow 2))
  have hdi : IntegrableOn (fun z => density a (t, z)) (tsupport (φ a)) :=
    ContinuousOn.integrableOn_compact (hφ a ha).2.1 (hdc.mono (hφ a ha).2.2)
  have amm (Q : V → ℝ) (hQ : ContinuousOn Q (c a).target)
      (hzero : ∀ z ∉ tsupport (φ a), Q z = 0) : Integrable Q := by
    have hc : HasCompactSupport Q := by
      apply (hφ a ha).2.1.mono'
      intro z hz
      by_contra hzφ
      exact hz (hzero z hzφ)
    have hcont : Continuous Q := by
      apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : z ∈ (c a).target
      · exact hQ.continuousAt ((c a).open_target.mem_nhds hz)
      · apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport (φ a)).isOpen_compl.mem_nhds
          (show z ∉ tsupport (φ a) from fun h => hz ((hφ a ha).2.2 h))] with y hy
        exact hzero y hy
    exact hcont.integrable_of_hasCompactSupport hc
  let c1D (i : Fin dA) (z : V) :=
    2 * φ a z ^ 2 * fA a i (t, z) * fderiv ℝ (fA a i) (t, z) (1, 0)
  let aXT (i : Fin dS) (z : V) := φ a z ^ 2 * ∑ j : Fin n,
    (fderiv ℝ (fun y => fS a i (t, y)) z (EuclideanSpace.single j 1)) ^ 2
  have hRi (i : Fin dA) : Integrable (c1D i) := amm _
    (((continuousOn_const.mul ((hφ a ha).1.continuous.continuousOn.pow 2)).mul
      (hAs i).continuousOn).mul (hAt i))
    (fun z hz => by simp [c1D, image_eq_zero_of_notMem_tsupport hz])
  have hGi (i : Fin dS) : Integrable (aXT i) := amm _
    (((hφ a ha).1.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ => (hSd i j).pow 2)))
    (fun z hz => by simp [aXT, image_eq_zero_of_notMem_tsupport hz])
  have hpi (z : V) : (∑ i, c1D i z) ≤ ε * (∑ i, aXT i z) +
      (C0 * B / ε + C0 * B) * (tsupport (φ a)).indicator
        (fun y => density a (t, y)) z := by
    by_cases hz : z ∈ tsupport (φ a)
    · rw [indicator_of_mem hz]
      have hp := mul_le_mul_of_nonneg_left (hpoint ε hε t ht a ha z hz)
        (sq_nonneg (φ a z))
      have hd0 : 0 ≤ density a (t, z) := by dsimp [density]; positivity
      have hb' := mul_le_mul_of_nonneg_right (a34 a ha z hz)
        (mul_nonneg (show 0 ≤ C0 / ε + C0 by positivity) hd0)
      have hcoeff : B * (C0 / ε + C0) = C0 * B / ε + C0 * B := by ring
      have apU : (∑ i, c1D i z) = φ a z ^ 2 *
          (∑ i, 2 * fA a i (t, z) * fderiv ℝ (fA a i) (t, z) (1, 0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [c1D]
        ring
      have oR : (∑ i, aXT i z) = φ a z ^ 2 *
          (∑ i, ∑ j : Fin n, (fderiv ℝ (fun y => fS a i (t, y)) z
            (EuclideanSpace.single j 1)) ^ 2) := by
        simp only [aXT, Finset.mul_sum]
      rw [apU, oR, ← hcoeff]
      change φ a z ^ 2 * (∑ i, 2 * fA a i (t, z) *
          fderiv ℝ (fA a i) (t, z) (1, 0)) ≤ φ a z ^ 2 *
          (ε * (∑ i, ∑ j : Fin n, (fderiv ℝ (fun y => fS a i (t, y)) z
            (EuclideanSpace.single j 1)) ^ 2) + (C0 / ε + C0) * density a (t, z)) at hp
      nlinarith only [hp, hb']
    · simp [c1D, aXT, indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
  have hineq := integral_mono (integrable_finsetSum _ (fun i _ => hRi i))
    (((integrable_finsetSum _ (fun i _ => hGi i)).const_mul ε).add
      ((hdi.integrable_indicator (isClosed_tsupport (φ a)).measurableSet).const_mul
        (C0 * B / ε + C0 * B))) hpi
  simp only [Pi.add_apply, integral_finsetSum _ (fun i _ => hRi i),
    integral_add ((integrable_finsetSum _ (fun i _ => hGi i)).const_mul ε)
      ((hdi.integrable_indicator (isClosed_tsupport (φ a)).measurableSet).const_mul
        (C0 * B / ε + C0 * B)), integral_const_mul,
    integral_finsetSum _ (fun i _ => hGi i),
    c1D, aXT, Pi.smul_apply, smul_eq_mul] at hineq
  rw [integral_indicator (f := fun z : V => density a (t, z))
    (μ := volume) (isClosed_tsupport (φ a)).measurableSet] at hineq
  exact hineq
theorem vNP
    {n dH dA dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x
    letI : MeasurableSpace V := borel _
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (qH : FH ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
      (qA : FA ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
      (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
      (s : Finset M) (φ : M → V → ℝ),
      (∀ a ∈ s, ContDiff ℝ ∞ (φ a) ∧ HasCompactSupport (φ a) ∧
        tsupport (φ a) ⊆ (chartAt V a).target) →
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
        (R R' : (t : ℝ) → (x : M) → BS x),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ (K : Set ℝ), IsCompact K → K ⊆ J ∩ J' →
          let c := chartAt V
          let eH := trivializationAt FH BH
          let eA := trivializationAt FA BA
          let eS := trivializationAt FS BS
          let H : (t : ℝ) → (x : M) → BH x :=
            fun t x => (F.metric t).inner x - (F'.metric t).inner x
          let A : (t : ℝ) → (x : M) → BA x := fun t x =>
            CovariantDerivative.difference
              (F.connection t).connection (F'.connection t).connection x
          let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
          let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
            qH ((eH a) (TotalSpace.mk' FH
              ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
          let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
            qA ((eA a) (TotalSpace.mk' FA
              ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
          let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
            qS ((eS a) (TotalSpace.mk' FS
              ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
          let density : M → ℝ × V → ℝ := fun a p =>
            (∑ i : Fin dH, (fH a i p) ^ 2) +
              (∑ i : Fin dA, (fA a i p) ^ 2) + (∑ i : Fin dS, (fS a i p) ^ 2)
          ∃ lambda C : ℝ, 0 < lambda ∧ 0 ≤ C ∧ ∀ t ∈ interior K,
            (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * fS a i (t, z) *
              fderiv ℝ (fS a i) (t, z) (1, 0)) ≤
                C * (∑ a ∈ s, ∫ z in tsupport (φ a), density a (t, z)) -
                lambda / 4 * (∑ a ∈ s, ∑ i, ∫ z, φ a z ^ 2 * ∑ j : Fin n,
                  (fderiv ℝ (fun y => fS a i (t, y)) z
                    (EuclideanSpace.single j 1)) ^ 2) := by
  let V := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FA := V →L[ℝ] V →L[ℝ] V
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] ℝ
  let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x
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
  let : MeasurableSpace V := borel _
  let : BorelSpace V := ⟨rfl⟩
  classical
  dsimp only
  intro qH qA qS s φ hφ J J' F F' R R' hR hR' K hK hKsub
  let c := chartAt V (M := M)
  let eT := fun a : M => trivializationAt V (TangentSpace (𝓡 n)) a
  let eH := trivializationAt FH BH
  let eA := trivializationAt FA BA
  let eS := trivializationAt FS BS
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let frame := fun a i x => (eT a).symmL ℝ x (e i)
  let G := fun (g : ℝ → RiemannianMetric n M) a (p : ℝ × V) =>
    ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) ((g p.1).inner ((c a).symm p.2)))).2
  let ai := fun g a p i d => ((G g a p).inverse (EuclideanSpace.proj d)) i
  let gamma := fun (g : ℝ → RiemannianMetric n M)
      (D : (t : ℝ) → aO (g t)) a (p : ℝ × V) i j l =>
    ((eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
      ((D p.1).connection (frame a j) ((c a).symm p.2)
        (frame a i ((c a).symm p.2)))) l
  let aZz := fun a (p : ℝ × V) => ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
    ((F.metric p.1).inner ((c a).symm p.2) - (F'.metric p.1).inner ((c a).symm p.2)))).2
  let bI4 := fun a (p : ℝ × V) => ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
    (CovariantDerivative.difference (F.connection p.1).connection
      (F'.connection p.1).connection ((c a).symm p.2)))).2
  let bAI := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
    (R p.1 ((c a).symm p.2) - R' p.1 ((c a).symm p.2)))).2
  let bfS := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
    (R p.1 ((c a).symm p.2)))).2
  let aPU := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
    (R' p.1 ((c a).symm p.2)))).2
  let raw := fun (T : FS) l j k m => (T (e j) (e k) (e m)) l
  let ag := fun (A : FA) i j l => (A (e j) (e i)) l
  let act := fun (g : Fin n → Fin n → Fin n → ℝ)
      (T : Fin n → Fin n → Fin n → Fin n → ℝ) d l j k m =>
    ∑ p : Fin n, (g d p l * T p j k m - g d j p * T l p k m -
      g d k p * T l j p m - g d m p * T l j k p)
  let div := fun (g : Fin n → Fin n → Fin n → ℝ)
      (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) l j k m =>
    ∑ i : Fin n, (act g (T i) i l j k m + ∑ p, g i p i * T p l j k m)
  let kp := fun a (p : ℝ × V) d l j k m =>
    fderiv ℝ (fun z => raw (aPU a (p.1, z)) l j k m) p.2 (e d) +
      act (gamma F'.metric F'.connection a p) (raw (aPU a p)) d l j k m
  let vp := fun a p i l j k m => ∑ d, ai F'.metric a p i d * kp a p d l j k m
  let w := fun a p i l j k m => ∑ d : Fin n,
    (ai F.metric a p i d * act (gamma F.metric F.connection a p)
        (raw (bAI a p)) d l j k m +
      -((G F.metric a p).inverse
        (aZz a p ((G F'.metric a p).inverse (EuclideanSpace.proj d)))) i *
          kp a p d l j k m +
      ai F.metric a p i d * act (ag (bI4 a p)) (raw (aPU a p)) d l j k m)
  let fH := fun a i p => qH (aZz a p) i
  let fA := fun a i p => qA (bI4 a p) i
  let fS := fun a i p => qS (bAI a p) i
  let principal := fun a (p : ℝ × V) i l j k m =>
    ∑ d, ai F.metric a p i d * ∑ β : Fin dS,
      raw (qS.symm (EuclideanSpace.single β 1)) l j k m *
        fderiv ℝ (fun z => fS a β (p.1, z)) p.2 (e d)
  let B : Fin n → Fin n → Fin n → Fin n → FS := fun l j k m => (EuclideanSpace.proj j).smulRight
    ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
  let contract := fun (T : Fin n → Fin n → Fin n → Fin n → ℝ) α =>
    ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α * T l j k m
  let U := fun a p α i => contract (w a p i) α
  let W := fun a p α => contract
    (div (gamma F.metric F.connection a p) (principal a p + w a p) +
      div (ag (bI4 a p)) (vp a p)) α
  let ric := fun (T : FS) u v => ∑ k, (T (e k) u v) k
  let a6G := fun (A : FH) (T : FS) u v w =>
    ∑ i : Fin n, ∑ j : Fin n, (A.inverse (EuclideanSpace.proj j)) i •
      (T (T u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (T (e j) u w) +
        (2 : ℝ) • T (e i) u (T v (e j) w) + ric T (T u v w) (e i) • e j -
        ric T u (e i) • T (e j) v w - ric T v (e i) • T u (e j) w -
        ric T w (e i) • T u v (e j))
  let qQ := fun a α p => ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α *
    ((a6G (G F.metric a p) (bfS a p) (e j) (e k) (e m) -
      a6G (G F'.metric a p) (aPU a p) (e j) (e k) (e m)) l)
  let density := fun a p => (∑ i : Fin dH, (fH a i p) ^ 2) +
    (∑ i : Fin dA, (fA a i p) ^ 2) + (∑ i : Fin dS, (fS a i p) ^ 2)
  obtain ⟨CU, CR, hCU, hCR, aqc⟩ := vNQ
    qH qA qS s (fun a => tsupport (φ a))
    (fun a ha => ⟨(hφ a ha).2.1, (hφ a ha).2.2⟩)
    J J' F F' R R' hR hR' K hK hKsub
  obtain ⟨CQ, hCQ, aQ9⟩ := vNR
    qH qS s (fun a => tsupport (φ a))
    (fun a ha => ⟨(hφ a ha).2.1, (hφ a ha).2.2⟩)
    J J' F F' R R' hR hR' K hK hKsub
  have hell (a : M) (ha : a ∈ s) : ∃ lambda : ℝ, 0 < lambda ∧
      ∀ t ∈ K, ∀ z ∈ tsupport (φ a), ∀ v : Fin n → ℝ,
        lambda * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, ai F.metric a (t, z) i j * v i * v j :=
    vNS F hK (fun t ht => (hKsub ht).1) a
      (hφ a ha).2.1 (hφ a ha).2.2
  let ikd := fun a : M => if ha : a ∈ s then Classical.choose (hell a ha) else 1
  have o3m (a : M) (ha : a ∈ s) : 0 < ikd a ∧
      ∀ t ∈ K, ∀ z ∈ tsupport (φ a), ∀ v : Fin n → ℝ,
        ikd a * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, ai F.metric a (t, z) i j * v i * v j := by
    dsimp only [ikd]
    rw [dif_pos ha]
    exact Classical.choose_spec (hell a ha)
  let lambdas := insert (1 : ℝ) (s.image ikd)
  have hne : lambdas.Nonempty := Finset.insert_nonempty _ _
  let lambda := lambdas.min' hne
  have aaY : 0 < lambda := by
    have hm : lambda ∈ lambdas := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]
      norm_num
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hm
      rw [← heq]
      exact (o3m a ha).1
  have eRe (a : M) (ha : a ∈ s) (t : ℝ) (ht : t ∈ K)
      (z : V) (hz : z ∈ tsupport (φ a)) (v : Fin n → ℝ) :
      lambda * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, ai F.metric a (t, z) i j * v i * v j := by
    have hle : lambda ≤ ikd a := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    exact (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans
      ((o3m a ha).2 t ht z hz v)
  have euw (a : M) {z : V} (hz : z ∈ (c a).target) :
      (c a).symm z ∈ (eT a).baseSet := by
    simpa only [eT, c, V, TangentBundle.trivializationAt_baseSet] using (c a).map_target hz
  have yQ (a : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × V => (G F.metric a p).inverse) (J ×ˢ (c a).target) := by
    have hs := (bI5 F.smooth a).2.2
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun p : ℝ × V => (p.1, (c a).symm p.2))
        (J ×ˢ (c a).target) := by
      apply contMDiffOn_fst.prodMk
      exact (contMDiffOn_chart_symm (H := V) (x := a)).comp contMDiffOn_snd
        (fun p hp => hp.2)
    have hcomp := hs.comp hc (fun p hp => ⟨hp.1, euw a hp.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffOn
  have o3n (a : M) (i j : Fin n) : ContDiffOn ℝ ∞
      (fun p : ℝ × V => ai F.metric a p i j) (J ×ˢ (c a).target) := by
    simpa only [ai, Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        ((yQ a).clm_apply (contDiffOn_const (c := EuclideanSpace.proj j)))
  let CT := CR / (lambda / 4) + CR + CQ
  have hCT : 0 ≤ CT := by dsimp only [CT]; positivity
  have bED (a : M) (ha : a ∈ s) :=
    vNT (I := Fin dS) hK
      (c a).open_target
      (a := fun t z i j => ai F.metric a (t, z) i j)
      (fun i j => (o3n a i j).continuousOn.mono
        (Set.prod_mono (fun t ht => (hKsub ht).1) subset_rfl))
      (fun t ht i j => ((o3n a i j).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz => ⟨(hKsub ht).1, hz⟩)).of_le (by simp))
      ((hφ a ha).1.of_le (by simp)) (hφ a ha).2.1 (hφ a ha).2.2
      aaY hCU hCT (eRe a ha)
  let ike := fun a : M => if ha : a ∈ s then Classical.choose (bED a ha) else 0
  have e80 (a : M) (ha : a ∈ s) : 0 ≤ ike a := by
    dsimp only [ike]
    rw [dif_pos ha]
    exact (Classical.choose_spec (bED a ha)).1
  let C := ∑ a ∈ s, ike a
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a ha => e80 a ha)
  refine ⟨lambda, C, aaY, hC, ?_⟩
  intro t ht
  have htK := interior_subset ht
  have htJ : t ∈ J ∩ J' := hKsub htK
  have htI : t ∈ interior (J ∩ J') := interior_mono hKsub ht
  obtain ⟨R0, hR0, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R1, hR1, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R0 = R := by
    funext r x
    ext u v w
    exact (hR0 r x u v w).trans (hR r x u v w).symm
  have dCQ : R1 = R' := by
    funext r x
    ext u v w
    exact (hR1 r x u v w).trans (hR' r x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from inter_subset_right) subset_rfl)
  have eRg := fQZ hF hF' F.connection F'.connection
  change (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * fS a i (t, z) *
      fderiv ℝ (fS a i) (t, z) (1, 0)) ≤
    C * (∑ a ∈ s, ∫ z in tsupport (φ a), density a (t, z)) -
    lambda / 4 * (∑ a ∈ s, ∑ i, ∫ z, φ a z ^ 2 * ∑ j : Fin n,
      (fderiv ℝ (fun y => fS a i (t, y)) z (EuclideanSpace.single j 1)) ^ 2)
  rw [Finset.mul_sum s _ C, Finset.mul_sum s _ (lambda / 4), ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have bfD : (c a).source ⊆ (eH a).baseSet := by
    simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, mem_univ x⟩
  have aM6 : (c a).source ⊆ (eA a).baseSet := by
    simp only [c, eA, V, FA, BA, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx⟩
  have btG : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx, hx⟩
  have gAT : ContDiffOn ℝ ∞ (fun p : ℝ × V => qH (aZz a p))
      ((J ∩ J') ×ˢ (c a).target) := by
    have h1 := bvS (E := BH) qH
      (fun r x => (F.metric r).inner x) hF a bfD
    have h2 := bvS (E := BH) qH
      (fun r x => (F'.metric r).inner x) hF' a bfD
    apply (h1.sub h2).congr
    intro p hp
    change qH ((eH a) (TotalSpace.mk' FH _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _
      (bfD ((c a).map_target hp.2)), map_sub, map_sub]
    rfl
  have dSd := bvS (E := BA) qA
    (fun r x => CovariantDerivative.difference
      (F.connection r).connection (F'.connection r).connection x) eRg a aM6
  have etA : ContDiffOn ℝ ∞ (fun p : ℝ × V => qS (bAI a p))
      ((J ∩ J') ×ˢ (c a).target) := by
    have h1 := bvS (E := BS) (J := J ∩ J') qS R
      (b6h.mono (Set.prod_mono inter_subset_left subset_rfl)) a btG
    have h2 := bvS (E := BS) (J := J ∩ J') qS R'
      (bXj.mono (Set.prod_mono inter_subset_right subset_rfl)) a btG
    apply (h1.sub h2).congr
    intro p hp
    change qS ((eS a) (TotalSpace.mk' FS _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _
      (btG ((c a).map_target hp.2)), map_sub, map_sub]
    rfl
  have hH (i : Fin dH) : ContinuousOn (fun z => fH a i (t, z)) (c a).target :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn gAT.continuousOn).comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨htJ, hz⟩)
  have hA (i : Fin dA) : ContinuousOn (fun z => fA a i (t, z)) (c a).target :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn dSd.continuousOn).comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨htJ, hz⟩)
  have hS (i : Fin dS) : ContDiffOn ℝ ∞ (fun z => fS a i (t, z)) (c a).target :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn etA).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨htJ, hz⟩)
  have hSj (i : Fin dS) : ContDiffOn ℝ ∞ (fS a i)
      (interior (J ∩ J') ×ˢ (c a).target) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn etA).mono
      (Set.prod_mono interior_subset subset_rfl)
  have hSt (i : Fin dS) : ContinuousOn
      (fun z => fderiv ℝ (fS a i) (t, z) (1, 0)) (c a).target :=
    (((hSj i).continuousOn_fderiv_of_isOpen
      (isOpen_interior.prod (c a).open_target) (by simp)).clm_apply continuousOn_const).comp
      (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨htI, hz⟩)
  have hdensity : ContinuousOn (fun z => density a (t, z)) (c a).target :=
    ((continuousOn_finsetSum _ (fun i _ => (hH i).pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (hA i).pow 2))).add
      (continuousOn_finsetSum _ (fun i _ => (hS i).continuousOn.pow 2))
  have cf9 := lyE
    qS J J' F F' R R' hR hR' a t htI
  have hU : ∀ α i, ContDiffOn ℝ 1 (fun z => U a (t, z) α i) (c a).target := cf9.1
  have hW : ∀ α, ContinuousOn (fun z => W a (t, z) α + qQ a α (t, z)) (c a).target :=
    cf9.2.1
  have htime : ∀ α, ∀ z ∈ (c a).target,
      fderiv ℝ (fS a α) (t, z) (1, 0) =
        (∑ i, fderiv ℝ (fun y => ∑ d, ai F.metric a (t, y) i d *
          fderiv ℝ (fun z => fS a α (t, z)) y (e d)) z (e i)) +
        (∑ i, fderiv ℝ (fun y => U a (t, y) α i) z (e i)) +
        (W a (t, z) α + qQ a α (t, z)) := cf9.2.2
  have hpoint (z : V) (hz : z ∈ tsupport (φ a)) :
      (∑ α, 2 * fS a α (t, z) * (W a (t, z) α + qQ a α (t, z))) ≤
        lambda / 4 * (∑ α, ∑ i, (fderiv ℝ (fun y => fS a α (t, y)) z (e i)) ^ 2) +
          CT * density a (t, z) := by
    have hg := (aqc a ha t htK z hz).2 (lambda / 4) (by positivity)
    have hq := aQ9 a ha t htK z hz
    have hq' : (∑ α, 2 * fS a α (t, z) * qQ a α (t, z)) ≤ CQ * density a (t, z) := by
      apply hq.trans
      apply mul_le_mul_of_nonneg_left _ hCQ
      dsimp only [density]
      have hA0 : 0 ≤ ∑ i, fA a i (t, z) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith
    change (∑ α, 2 * fS a α (t, z) * W a (t, z) α) ≤
      lambda / 4 * (∑ α, ∑ i, (fderiv ℝ (fun y => fS a α (t, y)) z (e i)) ^ 2) +
        (CR / (lambda / 4) + CR) * density a (t, z) at hg
    simp only [mul_add, Finset.sum_add_distrib]
    dsimp only [CT]
    linarith
  have hlocal := (Classical.choose_spec (bED a ha)).2 t htK
    (fun α z => fS a α (t, z))
    (fun α => (hS α).of_le (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
    (fun α z i => U a (t, z) α i) hU
    (fun α z => W a (t, z) α + qQ a α (t, z))
    (fun α z => fderiv ℝ (fS a α) (t, z) (1, 0)) hW hSt
    (fun z => density a (t, z)) hdensity
    (fun z _ => by dsimp only [density]; positivity)
    (fun z _ => by
      dsimp only [density]
      have hH0 : 0 ≤ ∑ i, fH a i (t, z) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hA0 : 0 ≤ ∑ i, fA a i (t, z) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      linarith)
    (fun z hz => (aqc a ha t htK z hz).1) hpoint htime
  have hco : Classical.choose (bED a ha) ≤ C := by
    have hle : ike a ≤ C := Finset.single_le_sum (fun b hb => e80 b hb) ha
    simpa only [ike, dif_pos ha] using hle
  exact hlocal.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_right hco (integral_nonneg (fun z => by
      dsimp only [density]; positivity))) _)
theorem vNn
    {n : ℕ} {M : Type u}
  [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] : cIT n M := by
  let V := Qa ℝ (Fin n)
  let : Qh (V →L[ℝ] V) := inferInstance
  let : Qs ℝ (V →L[ℝ] V) := inferInstance
  let : Qh (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Qs ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FA := V →L[ℝ] V →L[ℝ] V
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] ℝ
  let BA := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x
  let BS := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x
  let : Qh FH := inferInstance
  let : Qs ℝ FH := inferInstance
  let : Qh FA := inferInstance
  let : Qs ℝ FA := inferInstance
  let : Qh FS := inferInstance
  let : Qs ℝ FS := inferInstance
  let : ∀ x, AddCommGroup (BH x) := inferInstance
  let : ∀ x, Module ℝ (BH x) := inferInstance
  let : ∀ x, AddCommGroup (BA x) := inferInstance
  let : ∀ x, Module ℝ (BA x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  let : Qi V := borel _
  let : Qp V := ⟨rfl⟩
  classical
  intro J J' F F' hJ0 vNU oC
  obtain ⟨qH, qA, qS, s, φ, C0, hC0, hφ, _, acg⟩ :=
    vNG (n := n) (M := M)
  obtain ⟨R, R', hR, hR', b6h, bXj, jGS⟩ := acg J J' F F'
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eA := trivializationAt FA BA
  let eS := trivializationAt FS BS
  let H : (t : ℝ) → (x : M) → BH x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let A : (t : ℝ) → (x : M) → BA x := fun t x =>
    CovariantDerivative.difference (F.connection t).connection (F'.connection t).connection x
  let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
  let fH := fun (a : M) (i : Fin (Module.finrank ℝ FH)) (p : ℝ × V) =>
    qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
  let fA := fun (a : M) (i : Fin (Module.finrank ℝ FA)) (p : ℝ × V) =>
    qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
  let fS := fun (a : M) (i : Fin (Module.finrank ℝ FS)) (p : ℝ × V) =>
    qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
  let energy := fun {d : ℕ} (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
    ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
  let rate := fun {d : ℕ} (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
    ∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
      fderiv ℝ (f a i) (t, z) (1, 0)
  let E := fun t => energy fH t + energy fA t + energy fS t
  let density := fun (a : M) (p : ℝ × V) =>
    (∑ i, fH a i p ^ 2) + (∑ i, fA a i p ^ 2) + (∑ i, fS a i p ^ 2)
  let Rho := fun t => ∑ a ∈ s, ∫ z in tsupport (φ a), density a (t, z)
  let G := fun t => ∑ a ∈ s, ∑ i, ∫ z, φ a z ^ 2 * ∑ j : Fin n,
    (fderiv ℝ (fun y => fS a i (t, y)) z (EuclideanSpace.single j 1)) ^ 2
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from inter_subset_right) subset_rfl)
  have eRg := fQZ hF hF' F.connection F'.connection
  have aae (a : M) :
      (∀ i, Qr (fH a i) ((J ∩ J') ×ˢ (c a).target)) ∧
      (∀ i, Qr (fA a i) ((J ∩ J') ×ˢ (c a).target)) ∧
      (∀ i, Qr (fS a i) ((J ∩ J') ×ˢ (c a).target)) := by
    have bfD : (c a).source ⊆ (eH a).baseSet := by
      simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
        TangentBundle.trivializationAt_baseSet]
      exact fun x hx => ⟨hx, hx, mem_univ x⟩
    have aM6 : (c a).source ⊆ (eA a).baseSet := by
      simp only [c, eA, V, FA, BA, hom_trivializationAt_baseSet,
        TangentBundle.trivializationAt_baseSet]
      exact fun x hx => ⟨hx, hx, hx⟩
    have btG : (c a).source ⊆ (eS a).baseSet := by
      simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
        TangentBundle.trivializationAt_baseSet]
      exact fun x hx => ⟨hx, hx, hx, hx⟩
    have gAT : Qk ℝ ∞
        (fun p : ℝ × V => qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
          (H p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
      have h1 := bvS (E := BH) qH
        (fun t x => (F.metric t).inner x) hF a bfD
      have h2 := bvS (E := BH) qH
        (fun t x => (F'.metric t).inner x) hF' a bfD
      apply (h1.sub h2).congr
      intro p hp
      change qH ((eH a) (TotalSpace.mk' FH _ (_ - _))).2 = _
      rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _
        (bfD ((c a).map_target hp.2)), map_sub, map_sub]
      rfl
    have dSd := bvS (E := BA) qA A eRg a aM6
    have etA : Qk ℝ ∞
        (fun p : ℝ × V => qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
          (S p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
      have h1 := bvS (E := BS) (J := J ∩ J') qS R
        (b6h.mono (Set.prod_mono inter_subset_left subset_rfl)) a btG
      have h2 := bvS (E := BS) (J := J ∩ J') qS R'
        (bXj.mono (Set.prod_mono inter_subset_right subset_rfl)) a btG
      apply (h1.sub h2).congr
      intro p hp
      change qS ((eS a) (TotalSpace.mk' FS _ (_ - _))).2 = _
      rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _
        (btG ((c a).map_target hp.2)), map_sub, map_sub]
      rfl
    exact ⟨fun i => (EuclideanSpace.proj i).continuous.comp_continuousOn gAT.continuousOn,
      fun i => (EuclideanSpace.proj i).continuous.comp_continuousOn dSd.continuousOn,
      fun i => (EuclideanSpace.proj i).continuous.comp_continuousOn etA.continuousOn⟩
  intro b hb
  have hb0 : 0 ≤ b := hJ0.2 hb.1
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · exact oC
  let K := Icc (0 : ℝ) b
  have hKsub : K ⊆ J ∩ J' := fun t ht =>
    ⟨F.interval.out hJ0.1 hb.1 ht, F'.interval.out vNU.1 hb.2 ht⟩
  obtain ⟨hHc, hAc, hSc, hEc, hnonneg, hzero, hderiv, hbound, vNV⟩ :=
    jGS K isCompact_Icc hKsub
  obtain ⟨CM, hCM, d7⟩ := lyF (M := M) qH qS
  obtain ⟨CA, hCA, aeS⟩ := vNN
    qH qA qS s φ hφ J J' F F' oC R R' hR hR' K isCompact_Icc hKsub
  obtain ⟨lambda, CS, aaY, hCS, acn⟩ :=
    vNP
      qH qA qS s φ hφ J J' F F' R R' hR hR' K isCompact_Icc hKsub
  let B := (s.card : ℝ) * C0
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hC0
  have vNW (t : ℝ) (ht : t ∈ K) : Rho t ≤ B * E t := by
    have hp (a : M) (ha : a ∈ s) :
        (∫ z in tsupport (φ a), density a (t, z)) ≤ C0 * E t := by
      have hint {d : ℕ} (f : Fin d → ℝ × V → ℝ)
          (hf : ∀ i, Qr (f i) ((J ∩ J') ×ˢ (c a).target)) :
          IntegrableOn (fun z => ∑ i, f i (t, z) ^ 2) (tsupport (φ a)) :=
        ContinuousOn.integrableOn_compact (hφ a ha).2.1
          ((continuousOn_finsetSum _ (fun i _ =>
            ((hf i).comp (continuousOn_const.prodMk continuousOn_id)
              (fun z hz => ⟨hKsub ht, hz⟩)).pow 2)).mono (hφ a ha).2.2)
      have hHi := hint (fH a) (aae a).1
      have hAi := hint (fA a) (aae a).2.1
      have hSi := hint (fS a) (aae a).2.2
      dsimp only [density]
      have hsum := integral_add (hHi.add hAi) hSi
      have aqU := integral_add hHi hAi
      simp only [Pi.add_apply] at hsum aqU
      rw [hsum, aqU]
      exact hbound t ht a ha
    have hsum := Finset.sum_le_sum (s := s) (fun a ha => hp a ha)
    simpa only [Rho, Finset.sum_const, nsmul_eq_mul, B, mul_assoc] using hsum
  let C := (1 + CM) + ((CA / (lambda / 8) + CA) + CS) * B
  have vNX (t : ℝ) (ht : t ∈ interior K) : deriv E t ≤ C * E t := by
    have htK : t ∈ K := interior_subset ht
    have htJ : t ∈ interior (J ∩ J') := interior_mono hKsub ht
    obtain ⟨hH0, hA0, hS0, hE0⟩ := hnonneg t htK
    have hm := d7 s φ
      (fun a ha => ⟨(hφ a ha).1.continuous, (hφ a ha).2⟩)
      J J' F F' R R' hR hR' t htJ
    have ha := aeS (lambda / 8) (by positivity) t ht
    have hs := acn t ht
    change rate fH t ≤ energy fH t + CM * energy fS t at hm
    change rate fA t ≤ lambda / 8 * G t + (CA / (lambda / 8) + CA) * Rho t at ha
    change rate fS t ≤ CS * Rho t - lambda / 4 * G t at hs
    have hmE : rate fH t ≤ (1 + CM) * E t := by
      have vNY := mul_nonneg hCM hH0
      have vNZ := mul_nonneg hCM hA0
      dsimp only [E]
      nlinarith only [hm, hA0, hS0, vNY, vNZ]
    have hco : 0 ≤ (CA / (lambda / 8) + CA) + CS := by positivity
    have vN0 := mul_le_mul_of_nonneg_left (vNW t htK) hco
    have hG : 0 ≤ G t := Finset.sum_nonneg (fun a _ =>
      Finset.sum_nonneg (fun i _ => integral_nonneg (fun z =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))))
    have oR := mul_nonneg aaY.le hG
    rw [(hderiv t ht).2.2.2.deriv]
    change rate fH t + rate fA t + rate fS t ≤ C * E t
    dsimp only [C]
    nlinarith only [hmE, ha, hs, vN0, oR]
  have hE0 : E 0 = 0 := (vNV ⟨le_rfl, hbpos.le⟩ oC).2.2.2
  have fLa := o3l
    (a := (0 : ℝ)) (b := b) hEc
    (fun t ht => (hderiv t (by simpa [K] using ht)).2.2.2.differentiableAt)
    hE0 (fun t ht => (hnonneg t ht).2.2.2)
    (fun t ht => vNX t (by simpa [K] using ht))
  exact (hzero b ⟨hbpos.le, le_rfl⟩).mp (fLa ⟨hbpos.le, le_rfl⟩)
end PoincareMT.bY.Local
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance afqu : Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqv : Qs ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqw :
    Qh (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqx :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqy :
    Qh (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqz :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance jacobiAlongConnectionGroup :
    Qh (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedAddCommGroup
local instance afqA :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedSpace
def gMp {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (α : ℝ → M) (s : ℝ) :
    (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] Qa ℝ (Fin n) :=
  dow F T x (s, extChartAt (𝓡 n) x (α s))
def eXs {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (S : Set ℝ) (α : ℝ → M) (s : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  aEa F T x S (s, extChartAt (𝓡 n) x (α s))
    (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
def dVU {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (S : Set ℝ) (α : ℝ → M) (s : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  cgI F T x S (s, extChartAt (𝓡 n) x (α s))
    (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
def eeg {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (S : Set ℝ) (α : ℝ → M) (s : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  aYK S (extChartAt (𝓡 n) x).target (ac9 F T x)
    (s, extChartAt (𝓡 n) x (α s))
def yYU {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (S : Set ℝ) (α : ℝ → M) (s : ℝ) :
    (Qa ℝ (Fin n) × Qa ℝ (Fin n)) →L[ℝ]
      Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  dSe (gMp F T x α s)
    (eXs F T x S α s) (dVU F T x S α s)
    (eeg F T x S α s)
set_option maxHeartbeats 4000000 in
theorem mjz {J S U C : Set ℝ}
    (F : bY n M J) (jo : kD.{u}) (T : ℝ)
    (x : M) (α : ℝ → M) (hS : UniqueDiffOn ℝ S)
    (htime : ∀ s ∈ S, T - s ^ 2 ∈ J) (hCS : C ⊆ S)
    (hU : IsOpen U) (hCU : C ⊆ U)
    (hα : Qn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source) :
    Qk ℝ ∞ (gMp F T x α) C ∧
    Qk ℝ ∞ (eXs F T x S α) C ∧
    Qk ℝ ∞ (dVU F T x S α) C ∧
    Qk ℝ ∞ (eeg F T x S α) C := by
  let V := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hV : IsOpen V := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hCV : C ⊆ V := fun s hs ↦ ⟨hCU hs, hsrc hs⟩
  have hqV := dGe x α (hα.mono inter_subset_left)
    (show MapsTo α V (chartAt (EuclideanSpace ℝ (Fin n)) x).source from fun _ hs ↦ hs.2)
  have hq : Qk ℝ ∞ ((extChartAt (𝓡 n) x) ∘ α) C := hqV.mono hCV
  have hA : Qk ℝ ∞ (deriv ((extChartAt (𝓡 n) x) ∘ α)) C :=
    (hqV.deriv_of_isOpen hV (by simp)).mono hCV
  have hpoint : Qk ℝ ∞ (fun s ↦ (s, extChartAt (𝓡 n) x (α s))) C :=
    contDiffOn_id.prodMk hq
  have hmap : MapsTo (fun s ↦ (s, extChartAt (𝓡 n) x (α s))) C
      (S ×ˢ (extChartAt (𝓡 n) x).target) := by
    intro s hs
    exact ⟨hCS hs, (extChartAt (𝓡 n) x).map_source
      (by simpa only [extChartAt_source] using hsrc hs)⟩
  have dSD : Qk ℝ ∞ (fun s ↦
      ((s, extChartAt (𝓡 n) x (α s)), deriv ((extChartAt (𝓡 n) x) ∘ α) s)) C :=
    hpoint.prodMk hA
  have b2A : MapsTo (fun s ↦
      ((s, extChartAt (𝓡 n) x (α s)), deriv ((extChartAt (𝓡 n) x) ∘ α) s)) C
      ((S ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) :=
    fun s hs ↦ ⟨hmap hs, mem_univ _⟩
  have hB := (jFf F T x htime).comp hpoint hmap
  have hΓ := ((d88 F T x hS htime).comp hpoint hmap).clm_apply hA
  have hV₀ := jFx F jo T x hS htime
  have hV := hV₀.comp dSD b2A
  have hH := (dOY hS (isOpen_extChartAt_target (I := 𝓡 n) x)
    (ac9 F T x) (btE F T x htime)).comp hpoint hmap
  exact ⟨hB, hΓ, hV, hH⟩
theorem qcB {C : Set ℝ} {α : ℝ → M} {x : M} {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qz (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s) =
      acy (n := n) α C s := by
  rw [deD hx hα]
  unfold acy jV
  rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα]
set_option maxHeartbeats 1800000 in
theorem gMq {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {A B : ℝ} (hAB : A < B)
    (htime : ∀ s ∈ Icc A B, T - s ^ 2 ∈ J) (x : M) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc A B)
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qz (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (y p dp w : Qa ℝ (Fin n)) :
    cvF F T α (Icc A B) s (oX x y (α s))
        (oX x p (α s)) (oX x dp (α s)) (oX x w (α s)) =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s)) dp w -
        dVU F T x (Icc A B) α s y w +
        eeg F T x (Icc A B) α s p w := by
  have hq : extChartAt (𝓡 n) x (α s) ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hx)
  have aoS := gAf F jo T
    (uniqueDiffOn_Icc hAB) htime hx hs
    (fim hAB (isOpen_extChartAt_target (I := 𝓡 n) x) hs hq)
    (deriv ((extChartAt (𝓡 n) x) ∘ α) s) y w
  have d7 : eeg F T x (Icc A B) α s p w =
      4 * s * (F.connection (T - s ^ 2)).e4 (α s)
        (oX x p (α s)) (oX x w (α s)) := by
    unfold eeg
    rw [gAg F jo T x (uniqueDiffOn_Icc hAB) htime hs hq]
    simp only [smul_apply, smul_eq_mul, fQs jo _ hx]
  unfold cvF dVU
  rw [← qcB hx (uniqueDiffOn_Icc hAB s hs) hα,
    a5H F T hx s dp w, aoS, d7]
  ring
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qv M] [T3Space M] [Qi M] [Qp M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem yZ2
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n) :
    iEZ F (Icc (T - b) T) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let c := b / 2
  have hc : c ∈ Ioo 0 b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have ahv (s : ℝ) (hs : s ∈ Ioo 0 b) :=
    j2w hL akk G hmax hT ko acn
      hs.1 (hs.2.trans hbmax)
      (gMB hL akk G hmax hT ko acn
        hb hbmax hs.1 hs.2.le heq)
  let f := qep G c hc.1 (ahv c hc).1 (ahv c hc).2
  have hf : (f : Qa ℝ (Fin n) → M) = cCY G c := by
    funext y
    exact qeq G c hc.1 (ahv c hc).1 (ahv c hc).2 y
  have hv (s : ℝ) (hs : s ∈ Ioo 0 b) (Z : Qb (𝓡 n) p) :
      jV (G.gamma Z) s =
        G.toapa.aGm Z s ((2 * s)⁻¹ • Z) := by
    obtain ⟨x, rfl⟩ := (apY (F.metric T) p).surjective Z
    exact y4g hL akk G hmax hT ko
      acn hb hbmax heq x hs.1 hs.2
  have aap (s : ℝ) (hs : s ∈ Ioo 0 b) :
      cCY G s = (f : Qa ℝ (Fin n) → M) := by
    rw [hf]
    funext y
    exact y4h G hbmax.le f.symm hv y hs hc
  apply y4f hb
    (fun t ht ↦ ko ⟨by linarith [ht.1], ht.2⟩) f.symm
  intro s hs q v w
  apply y4i (F.metric (T - s)) f _ q v w
  intro x u v
  rw [← aap s hs]
  exact y4j G hs.1 (ahv s hs).1 (ahv s hs).2
    (fun x u v ↦ mj4 hL akk G hmax hT ko
      acn hb hbmax heq x u v hs.1 hs.2) x u v
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
namespace aO
noncomputable def bQp (D : aO g) (f h : M → ℝ) (x : M) : ℝ :=
  D.laplacian h x - 2 * mvfderiv (𝓡 n) h x (D.gradient f x)
theorem qjJ (D : aO g) (f : M → ℝ)
    {h k : M → ℝ} (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (hk : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (x : M) :
    D.bQp f (fun y ↦ h y + k y) x =
      D.bQp f h x + D.bQp f k x := by
  rw [bQp, D.laplacian_add hh hk,
    mvfderiv_fun_add ((hh x).mdifferentiableAt (by simp))
      ((hk x).mdifferentiableAt (by simp))]
  simp only [bQp, add_apply]
  ring
theorem qjK (D : aO g) (f : M → ℝ)
    {h k : M → ℝ} (hh : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (hk : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (x : M) :
    D.bQp f (fun y ↦ h y - k y) x =
      D.bQp f h x - D.bQp f k x := by
  rw [bQp, D.laplacian_sub hh hk,
    mvfderiv_fun_sub ((hh x).mdifferentiableAt (by simp))
      ((hk x).mdifferentiableAt (by simp))]
  simp only [bQp, sub_apply]
  ring
theorem qjL (D : aO g) (f h : M → ℝ)
    (c : ℝ) (x : M) :
    D.bQp f (fun y ↦ c * h y) x = c * D.bQp f h x := by
  rw [bQp, D.beZ, bsq, bQp]
  ring
@[simp] theorem qjI (D : aO g) (f : M → ℝ)
    (c : ℝ) (x : M) : D.bQp f (fun _ ↦ c) x = 0 := by
  simp [bQp, laplacian, k8, axg, mvfderiv_const]
end aO
namespace bY
variable {J : Set ℝ}
noncomputable def dVE (F : bY n M J)
    (f : M × ℝ → ℝ) (t : ℝ) (x : M) : ℝ :=
  -t * (2 * (F.connection t).laplacian (fun y ↦ f (y, t)) x -
      (F.metric t).inner x ((F.connection t).gradient (fun y ↦ f (y, t)) x)
        ((F.connection t).gradient (fun y ↦ f (y, t)) x) +
      (F.connection t).aF x) + f (x, t) - n
theorem zjF (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (y, t))) (x : M) :
    let D := F.connection t
    let φ := fun y ↦ f (y, t)
    D.bQp φ (F.dVE f t) x =
      -t * (2 * D.bQp φ (D.laplacian φ) x -
        D.bQp φ (fun y ↦ (F.metric t).inner y (D.gradient φ y)
          (D.gradient φ y)) x + D.bQp φ D.aF x) +
      D.bQp φ φ x := by
  let D := F.connection t
  let φ := fun y ↦ f (y, t)
  let L := D.laplacian φ
  let N := fun y ↦ (F.metric t).inner y (D.gradient φ y) (D.gradient φ y)
  let R := D.aF
  have hL : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L := D.bBM hf
  have hN : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ N := D.bBL hf hf
  have hR : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ R := D.atH
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * L y - N y + R y) :=
    ((contMDiff_const.mul hL).sub hN).add hR
  have hB : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ -t * (2 * L y - N y + R y) + φ y) :=
    (contMDiff_const.mul hA).add hf
  have hT : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ -t * (2 * L y - N y + R y)) := contMDiff_const.mul hA
  have h2L : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * L y) :=
    contMDiff_const.mul hL
  have zjK : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ 2 * L y - N y) :=
    h2L.sub hN
  change D.bQp φ (fun y ↦ -t * (2 * L y - N y + R y) + φ y - (n : ℝ)) x = _
  rw [D.qjK φ hB contMDiff_const, D.qjI, sub_zero,
    D.qjJ φ hT hf, D.qjL,
    D.qjJ φ zjK hR, D.qjK φ h2L hN,
    D.qjL]
end bY
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem zcX (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qk ℝ 2 f U)
    (hh : ∀ v w : Qa ℝ (Fin n),
      Qk ℝ ∞ (fun x => D.k8 f x v w) U) :
    Qk ℝ ∞ f U := by
  have hfd : Qk ℝ ∞ (fderiv ℝ f) U := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero =>
      exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).of_le (by norm_num)
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨?_, by simp, ?_⟩
      · exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
          (by norm_num)
      · apply contDiffOn_clm_apply.mpr
        intro v
        apply contDiffOn_clm_apply.mpr
        intro w
        have hh' := (hh v w).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hΓ' := D.bEz.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hright : Qk ℝ (k : ℕ∞ω)
            (fun x => D.k8 f x v w +
              fderiv ℝ f x (D.ajw x v w)) U :=
          hh'.add (ih.clm_apply
            ((hΓ'.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
        apply hright.congr
        intro x hx
        have h := D.j3B
          (hf.contDiffAt (hU.mem_nhds hx)) v w
        change fderiv ℝ (fderiv ℝ f) x v w = _
        exact sub_eq_iff_eq_add.mp h.symm
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  exact ⟨hf.differentiableOn (by norm_num), hfd⟩
theorem zcY (D : aO g)
    (v w : Qa ℝ (Fin n)) :
    Qy ℝ ∞ (fun x => D.e4 x v w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hX (i : Fin 2) : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : Qa ℝ (Fin n) => TotalSpace.mk'
        (Qa ℝ (Fin n)) y (E := Qb (𝓡 n)) (![v, w] i)) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using (contMDiffAt_const
      (I := 𝓡 n) (I' := 𝓡 n) (c := ![v, w] i) (x := x) (n := ∞))⟩
  have h := D.c7i.ceh
    (X := fun i _ => ![v, w] i) hX
  simpa [v9] using h.contDiffAt
end PoincareMT.aO
end
section
set_option linter.style.haveILetI false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open Poincare.Geometry.Riemannian.akh
namespace bMS
variable {P : Type u} [Qc P]
  [Qd (Qa ℝ (Fin 3)) P] [Qe (𝓡 3) ∞ P]
theorem qhQ (d : bMS (P := P)) :
    letI := d.aFT
    letI := d.a0Z
    letI := d.a4F
    ∀ p : d.surface, ∀ v w : TangentSpace (𝓡 2) p,
      (d.cC3 (-1)).inner p v w =
        2 * (ady 2).inner (d.aEC p)
          (mfderiv (𝓡 2) (𝓡 2) d.aEC p v)
          (mfderiv (𝓡 2) (𝓡 2) d.aEC p w) := by
  letI := d.aFT
  letI := d.a0Z
  letI := d.a4F
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  intro p v w
  rw [d.gKS (-1) (by norm_num), buU,
    RiemannianMetric.a8E]
  have hd := mfderiv_comp p
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiable (by simp) _)
    (d.aEC.contMDiff.mdifferentiable (by simp) p)
  change mfderiv (𝓡 2) (𝓡 3) (fun s : d.surface => (d.aEC s).1) p = _ at hd
  rw [hd]
  norm_num
theorem zdK (d : bMS (P := P)) :
    letI := d.aFT
    letI := d.a0Z
    letI := d.a4F
    ∀ e : Diffeomorph (𝓡 2) (𝓡 2) d.surface d.surface ∞,
      (∀ p : d.surface, ∀ v w : TangentSpace (𝓡 2) p,
        (d.cC3 (-1)).inner p v w =
          (d.cC3 (-1)).inner (e p)
            (mfderiv (𝓡 2) (𝓡 2) e p v) (mfderiv (𝓡 2) (𝓡 2) e p w)) →
      let k := (d.aEC.symm.trans e).trans d.aEC
      ∀ x : aZ, ∀ v w : TangentSpace (𝓡 2) x,
        (ady 2).inner x v w =
          (ady 2).inner (k x)
            (mfderiv (𝓡 2) (𝓡 2) k x v) (mfderiv (𝓡 2) (𝓡 2) k x w) := by
  letI := d.aFT
  letI := d.a0Z
  letI := d.a4F
  intro e he k x v w
  let a := d.aEC
  have hsrc (v : TangentSpace (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 2) a (a.symm x)
        (mfderiv (𝓡 2) (𝓡 2) a.symm x v) = v := by
    have h := mfderiv_comp x (a.contMDiff.mdifferentiable (by simp) _)
      (a.symm.contMDiff.mdifferentiable (by simp) x)
    have hcomp : a ∘ a.symm = id := by funext y; exact a.apply_symm_apply y
    rw [hcomp, mfderiv_id] at h
    exact congrArg (fun L => L v) h.symm
  have aKg (v : TangentSpace (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 2) a (e (a.symm x))
        (mfderiv (𝓡 2) (𝓡 2) e (a.symm x)
          (mfderiv (𝓡 2) (𝓡 2) a.symm x v)) =
        mfderiv (𝓡 2) (𝓡 2) k x v := by
    have h := mfderiv_comp x (a.contMDiff.mdifferentiable (by simp) _)
      ((e.contMDiff.comp a.symm.contMDiff).mdifferentiable (by simp) x)
    rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
      (a.symm.contMDiff.mdifferentiable (by simp) x)] at h
    exact congrArg (fun L => L v) h.symm
  have h := he (a.symm x) (mfderiv (𝓡 2) (𝓡 2) a.symm x v)
    (mfderiv (𝓡 2) (𝓡 2) a.symm x w)
  rw [d.qhQ, d.qhQ,
    hsrc, hsrc, aKg, aKg] at h
  change 2 * (ady 2).inner (a (a.symm x)) v w =
    2 * (ady 2).inner (k x)
      (mfderiv (𝓡 2) (𝓡 2) k x v) (mfderiv (𝓡 2) (𝓡 2) k x w) at h
  rw [a.apply_symm_apply] at h
  linarith
end bMS
namespace a3l
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
  {S : akq 3 M} {G : apL S}
theorem zdJ (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    ∀ (f : q.product.surface → q.product.surface) (g : ℝ → ℝ),
      ContMDiff (𝓡 2) (𝓡 2) ∞ f → Function.Involutive f →
      (∀ s z, q.involution (s, z) = (f s, g z)) →
      Isometry (fun x : aZ =>
        q.product.aEC (f (q.product.aEC.symm x))) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  intro f g hf hfi xg
  let e : Diffeomorph (𝓡 2) (𝓡 2) q.product.surface q.product.surface ∞ :=
    { toFun := f
      invFun := f
      left_inv := hfi
      right_inv := hfi
      contMDiff_toFun := hf
      contMDiff_invFun := hf }
  exact sBu (by norm_num)
    ((q.product.aEC.symm.trans e).trans q.product.aEC)
    (q.product.zdK e (q.zdG f g xg))
end a3l
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
open Set Filter Bundle
noncomputable section
namespace PoincareMT.aO
private theorem zd1 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (v w : Qa ℝ (Fin n)) :
    Qy ℝ ∞ (fun x => D.e4 x v w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hconst (z : Qa ℝ (Fin n)) :
      Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y : Qa ℝ (Fin n) =>
          TotalSpace.mk' (Qa ℝ (Fin n)) y (E := Qb (𝓡 n)) z) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using
      (contMDiffAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := z) (x := x) (n := ∞))⟩
  have h := D.c7i.ceh
    (x := x) (X := ![fun _ => v, fun _ => w])
    (by intro i; fin_cases i <;> exact hconst _)
  exact contMDiffAt_iff_contDiffAt.mp h
private theorem zd2 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → ℝ} {lambda : ℝ}
    (hf : Qk ℝ 2 f U)
    (adR : ∀ x ∈ U, ∀ v w,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    Qk ℝ ∞ f U := by
  have hfd : Qk ℝ ∞ (fderiv ℝ f) U := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero =>
      exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).of_le (by norm_num)
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨?_, by simp, ?_⟩
      · exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
          (by norm_num)
      · apply contDiffOn_clm_apply.mpr
        intro v
        apply contDiffOn_clm_apply.mpr
        intro w
        have hg' := (contDiff_iff_contDiffAt.mpr g.afL).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hR' := (zd1 D v w).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hΓ' := D.bEz.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hright : Qk ℝ (k : ℕ∞ω)
            (fun x => lambda * g.jd x v w - D.e4 x v w +
              fderiv ℝ f x (D.ajw x v w)) U :=
          ((contDiffOn_const.mul ((hg'.contDiffOn.clm_apply contDiffOn_const).clm_apply
            contDiffOn_const)).sub hR'.contDiffOn).add
              (ih.clm_apply ((hΓ'.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
        apply hright.congr
        intro x hx
        have h := D.j3B
          (hf.contDiffAt (hU.mem_nhds hx)) v w
        have heq := adR x hx v w
        change fderiv ℝ (fderiv ℝ f) x v w = _
        dsimp only [RiemannianMetric.jd]
        rw [h] at heq
        rw [add_comm] at heq
        exact (sub_eq_iff_eq_add.mp (eq_sub_of_add_eq heq))
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  exact ⟨hf.differentiableOn (by norm_num), hfd⟩
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem j3G (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 n) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
  intro p
  let c := extChartAt (𝓡 n) p
  have hc : IsOpen c.target := isOpen_extChartAt_target p
  have hpc : c p ∈ c.target := mem_extChartAt_target p
  have hcs : Qn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p
  have a6y (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p) hy)
  have hpos : ∀ y ∈ c.target, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < g.c7 c.symm y v v := by
    intro y hy v hv
    change 0 < g.inner (c.symm y)
      (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)
    apply g.pos
    intro hz
    exact hv ((a6y y hy).injective (by simpa using hz))
  obtain ⟨gE, DE, V, hV, hpV, hVc, d7⟩ :=
    RiemannianMetric.aIZ hc hpc
      (g.c7 c.symm) (g.apf p)
      (fun y _ v w => g.symm (c.symm y) _ _) hpos
  have hfcomp : Qk ℝ 2 (f ∘ c.symm) V := by
    intro y hy
    exact ((hf (c.symm y)).comp y
      ((hcs.contMDiffAt (hc.mem_nhds (hVc hy))).of_le
        (by norm_cast : (2 : ℕ∞ω) ≤ ∞))).contDiffAt.contDiffWithinAt
  have heq (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (v w : Qb (𝓡 n) y) :
      gE.inner y v w = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y w) := by
    change gE.jd y v w = _
    rw [d7 y hy]
    rfl
  have zd3 : ∀ y ∈ V, ∀ v w,
      DE.e4 y v w + DE.k8 (f ∘ c.symm) y v w = lambda * gE.inner y v w := by
    intro y hy v w
    rw [DE.gMU D
      (hcs.contMDiffAt (hc.mem_nhds (hVc hy)))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => a6y z (hVc hz))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => heq z hz)
      (hf (c.symm y)) v w,
      DE.bgB D hV (hcs.mono hVc) heq hy v w,
      adR, ← heq y hy v w]
  have hs := zd2 DE hV hfcomp zd3
  rw [contMDiffAt_iff_source]
  simpa only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
    (hs.contDiffAt (hV.mem_nhds hpV)).contMDiffAt
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Function Filter TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
private theorem qiK
    {n : ℕ} {N P L : Type*} [Qc N] [Qc P] [Qc L]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) P]
    [Qd (Qa ℝ (Fin n)) L]
    {F : N → L} {G : P → L} {e : N → P}
    (hF : Qg (𝓡 n) (𝓡 n) ∞ F)
    (hG : Qw (𝓡 n) (𝓡 n) ∞ G) (hGi : Injective G)
    (he : ∀ x, G (e x) = F x) : Qg (𝓡 n) (𝓡 n) ∞ e := by
  intro x
  have hloc := hG (e x)
  have hi : Ql (𝓡 n) (𝓡 n) ∞ hloc.localInverse (F x) := by
    rw [← he x]
    exact hloc.localInverse_contMDiffAt
  apply (hi.comp x (hF x)).congr_of_eventuallyEq
  have hn := hloc.localInverse_eventuallyEq_right
  rw [he x] at hn
  filter_upwards [(hF x).continuousAt.tendsto.eventually hn] with y hy
  apply hGi
  exact (he y).trans hy.symm
theorem zf6
    {n : ℕ} {N P L : Type*} [Qc N] [Qc P] [Qc L]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) P]
    [Qd (Qa ℝ (Fin n)) L]
    {F : N → L} {G : P → L}
    (hF : Qw (𝓡 n) (𝓡 n) ∞ F)
    (hG : Qw (𝓡 n) (𝓡 n) ∞ G)
    (hFi : Injective F) (hGi : Injective G) (hrange : range F = range G) :
    ∃ e : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ P, ∀ x, G (e x) = F x := by
  classical
  have hpre (x : N) : ∃ y : P, G y = F x := by
    apply mem_range.mp
    rw [← hrange]
    exact mem_range_self x
  choose e he using hpre
  have hbij : Bijective e := by
    constructor
    · intro x y hxy
      apply hFi
      rw [← he x, ← he y, hxy]
    · intro y
      have hy : G y ∈ range F := hrange ▸ mem_range_self y
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, hGi ((he x).trans hx)⟩
  let E := Equiv.ofBijective e hbij
  have hEs : Qg (𝓡 n) (𝓡 n) ∞ E :=
    qiK hF.contMDiff hG hGi he
  have fjU : ∀ y, F (E.symm y) = G y := by
    intro y
    rw [← he (E.symm y)]
    exact congrArg G (E.apply_symm_apply y)
  exact ⟨{ E with
    contMDiff_toFun := hEs
    contMDiff_invFun := qiK
      hG.contMDiff hF hFi fjU }, he⟩
private theorem qiL
    {n : ℕ} {N L : Type*} [Qc N] [Qc L]
    [Qd (Qa ℝ (Fin n)) N]
    [Qd (Qa ℝ (Fin n)) L]
    [CompactSpace N] [Qv N] [T2Space L]
    {F : N → L} (hF : Qw (𝓡 n) (𝓡 n) ∞ F) (x : N) :
    range F = connectedComponent (F x) := by
  have hc := hF.contMDiff.continuous
  have hclopen : IsClopen (range F) := ⟨(isCompact_range hc).isClosed, hF.isOpen_range⟩
  exact (isPreconnected_range hc).subset_connectedComponent (mem_range_self x)
    |>.antisymm (hclopen.connectedComponent_subset (mem_range_self x))
end Poincare.Manifold
namespace PoincareMT.RiemannianMetric
theorem zf7
    {N P : Type*} [Qc N] [Qc P] [T3Space N] [T3Space P]
    [Qi N] [Qp N] [Qi P] [Qp P]
    [Qd (Qa ℝ (Fin 2)) N]
    [Qd (Qa ℝ (Fin 2)) P]
    [Qe (𝓡 2) ∞ N] [Qe (𝓡 2) ∞ P] [CompactSpace N] [CompactSpace P]
    (gN : RiemannianMetric 2 N) (gP : RiemannianMetric 2 P)
    (e : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ P)
    (d7 : ∀ x (v : Qb (𝓡 2) x), gN.inner x v v ≤
      gP.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v)) :
    gN.e6.real univ ≤ gP.e6.real univ := by
  let h : RiemannianMetric 2 N := Induced.aOU gP e e.contMDiff
    (fun x => (e.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp) |>.injective)
  have aeW := h.mmK gN (by norm_num : (0 : ℝ) < 1)
    (fun x v => by
      change gN.inner x v v ≤ 1 * gP.inner (e x)
        (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v)
      simpa only [one_mul] using d7 x v)
  have hvol := jev h gP e (fun _ _ _ => rfl) univ
  have kHG : (e : N → P) '' univ = univ :=
    image_univ_of_surjective (show Surjective (e : N → P) from e.surjective)
  rw [kHG] at hvol
  simpa only [one_mul, Measure.real, ← hvol] using aeW
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {M N P : Type*} [Qc M] [Qc N] [Qc P]
  [T2Space M] [T3Space N] [T3Space P]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 2)) N]
  [Qd (Qa ℝ (Fin 2)) P]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 2) ∞ N] [Qe (𝓡 2) ∞ P]
  [CompactSpace N] [Qv N] [CompactSpace P] [Qv P]
  {g : RiemannianMetric 3 M}
omit [T3Space N] [T3Space P] in
theorem zf8
    (D : aO g) {f : M → ℝ}
    (hf : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.cih f))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry Φ))
    {c d : ℝ} (hc : a < c) (hd : a < d)
    (F : N → akZ f (g.ahS hf) c)
    (G : P → akZ f (g.ahS hf) d)
    (hF : Qg (𝓡 2) (𝓡 3) ∞ (aai f (g.ahS hf) c ∘ F))
    (hG : Qg (𝓡 2) (𝓡 3) ∞ (aai f (g.ahS hf) d ∘ G))
    (hFi : Injective F) (hGi : Injective G)
    (hFd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3)
      (aai f (g.ahS hf) c ∘ F) x))
    (hGd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3)
      (aai f (g.ahS hf) d ∘ G) x))
    (x₀ : N) (y₀ : P)
    (hbase : Φ (d - c) (aai f (g.ahS hf) c (F x₀)) =
      aai f (g.ahS hf) d (G y₀)) :
    ∃ e : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ P, ∀ x,
      aai f (g.ahS hf) d (G (e x)) =
        Φ (d - c) (aai f (g.ahS hf) c (F x)) := by
  let U := g.ahS hf
  let hreg := g.atu hf
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg 2 c
  let := ahu hf U hreg 2 d
  let := alx hf U hreg 2 c
  let := alx hf U hreg 2 d
  obtain ⟨eL, heL⟩ := D.zf9 hf ha h0 hΦ hadd hs hc hd
  have hFl := Poincare.Manifold.qiM
    hf U hreg c F hF hFd
  have hGl := Poincare.Manifold.qiM
    hf U hreg d G hG hGd
  have hFt : Qw (𝓡 2) (𝓡 2) ∞ (eL ∘ F) :=
    fun x => (hFl x).comp (𝓡 2) (akZ f U d) (eL.isLocalDiffeomorph (F x))
  have aYT : eL (F x₀) = G y₀ := by
    apply (bHy f U d).injective
    exact (heL (F x₀)).trans hbase
  have hrange : range (eL ∘ F) = range G := by
    rw [Poincare.Manifold.qiL hFt x₀,
      Poincare.Manifold.qiL hGl y₀]
    exact congrArg connectedComponent aYT
  obtain ⟨e, he⟩ := Poincare.Manifold.zf6
    hFt hGl (eL.injective.comp hFi) hGi hrange
  exact ⟨e, fun x => (congrArg (aai f U d) (he x)).trans (heL (F x))⟩
theorem zga
    [Qi N] [Qp N] [Qi P] [Qp P]
    (D : aO g) {f : M → ℝ}
    (hf : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    (agQ : ∀ y, a < f y → ∀ w : Qb (𝓡 3) y,
      mvfderiv (𝓡 3) f y w = 0 → 0 ≤ D.k8 f y w w)
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.cih f))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry Φ))
    {c d : ℝ} (hc : a < c) (hcd : c ≤ d)
    (F : N → akZ f (g.ahS hf) c)
    (G : P → akZ f (g.ahS hf) d)
    (hF : Qg (𝓡 2) (𝓡 3) ∞ (aai f (g.ahS hf) c ∘ F))
    (hG : Qg (𝓡 2) (𝓡 3) ∞ (aai f (g.ahS hf) d ∘ G))
    (hFi : Injective F) (hGi : Injective G)
    (hFd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3)
      (aai f (g.ahS hf) c ∘ F) x))
    (hGd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3)
      (aai f (g.ahS hf) d ∘ G) x))
    (gN : RiemannianMetric 2 N) (gP : RiemannianMetric 2 P)
    (hN : ∀ x (v w : Qb (𝓡 2) x), gN.inner x v w =
      g.inner (aai f (g.ahS hf) c (F x))
        (mfderiv (𝓡 2) (𝓡 3) (aai f (g.ahS hf) c ∘ F) x v)
        (mfderiv (𝓡 2) (𝓡 3) (aai f (g.ahS hf) c ∘ F) x w))
    (hP : ∀ x (v w : Qb (𝓡 2) x), gP.inner x v w =
      g.inner (aai f (g.ahS hf) d (G x))
        (mfderiv (𝓡 2) (𝓡 3) (aai f (g.ahS hf) d ∘ G) x v)
        (mfderiv (𝓡 2) (𝓡 3) (aai f (g.ahS hf) d ∘ G) x w))
    (x₀ : N) (y₀ : P)
    (hbase : Φ (d - c) (aai f (g.ahS hf) c (F x₀)) =
      aai f (g.ahS hf) d (G y₀)) :
    ∃ e : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ P,
      (∀ x, aai f (g.ahS hf) d (G (e x)) =
        Φ (d - c) (aai f (g.ahS hf) c (F x))) ∧
      (∀ x (v : Qb (𝓡 2) x), gN.inner x v v ≤
        gP.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v)) ∧
      gN.e6.real univ ≤ gP.e6.real univ := by
  obtain ⟨e, he⟩ := D.zf8
    hf ha h0 hΦ hadd hs hc (hc.trans_le hcd) F G hF hG hFi hGi hFd hGd x₀ y₀ hbase
  let F₀ := aai f (g.ahS hf) c ∘ F
  let G₀ := aai f (g.ahS hf) d ∘ G
  have hFs : Qg (𝓡 3) (𝓡 3) ∞ (Φ (d - c)) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have d7 (x : N) (v : Qb (𝓡 2) x) : gN.inner x v v ≤
      gP.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v) := by
    have oW : f ∘ F₀ = fun _ => c := funext (fun y => (F y).2)
    have aks : mvfderiv (𝓡 3) f (F₀ x) (mfderiv (𝓡 2) (𝓡 3) F₀ x v) = 0 := by
      have hd := mvfderiv_comp x ((hf _).mdifferentiableAt (by simp))
        ((hF x).mdifferentiableAt (by simp))
      rw [oW, mvfderiv_const] at hd
      exact (congrArg (fun L => L v) hd).symm
    have hexp := D.zgb hf hs h0 hΦ ha agQ
      (show a < f (F₀ x) by rw [show f (F₀ x) = c from (F x).2]; exact hc)
      (mfderiv (𝓡 2) (𝓡 3) F₀ x v) aks (sub_nonneg.mpr hcd)
    have hcomp : G₀ ∘ e = Φ (d - c) ∘ F₀ := funext he
    have hd := mfderiv_comp x ((hFs _).mdifferentiableAt (by simp))
      ((hF x).mdifferentiableAt (by simp))
    rw [← hcomp, mfderiv_comp x ((hG _).mdifferentiableAt (by simp))
      ((e.contMDiff x).mdifferentiableAt (by simp))] at hd
    have hv := congrArg (fun L => L v) hd
    change mfderiv (𝓡 2) (𝓡 3) G₀ (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) =
      mfderiv (𝓡 3) (𝓡 3) (Φ (d - c)) (F₀ x) (mfderiv (𝓡 2) (𝓡 3) F₀ x v) at hv
    have hpoint : G₀ (e x) = Φ (d - c) (F₀ x) := he x
    rw [hN, hP]
    change g.inner (F₀ x) (mfderiv (𝓡 2) (𝓡 3) F₀ x v)
      (mfderiv (𝓡 2) (𝓡 3) F₀ x v) ≤
      g.inner (G₀ (e x))
        (mfderiv (𝓡 2) (𝓡 3) G₀ (e x) (mfderiv (𝓡 2) (𝓡 2) e x v))
        (mfderiv (𝓡 2) (𝓡 3) G₀ (e x) (mfderiv (𝓡 2) (𝓡 2) e x v))
    rw [hv, hpoint]
    exact hexp
  exact ⟨e, he, d7, gN.zf7 gP e d7⟩
end PoincareMT.aO
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qi M] [Qp M]
  [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem j4f (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    (∫ x, D.laplacian f x ∂g.e6) = 0 := by
  simpa only [one_mul, D.aha, mvfderiv_const, zero_apply, integral_zero, neg_zero]
    using D.dkE (u := fun _ => 1) contMDiff_const hf
      (HasCompactSupport.of_compactSpace _)
theorem zkD (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    2 * (∫ x, (D.laplacian f x) ^ 2 ∂g.e6) =
      2 * (∫ x, ∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 ∂g.e6) +
      ∫ x, D.aF x * g.inner x (D.gradient f x) (D.gradient f x)
        ∂g.e6 := by
  have hn : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) := by
    intro x
    have oR := D.aH7 (hf x)
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR)).2
  have hh := (D.g8z hf).continuous.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun x => D.aF x *
      g.inner x (D.gradient f x) (D.gradient f x)) g.e6 :=
    (D.atH.mul hn).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd := D.c66 (D.bBM hf) hf
    (HasCompactSupport.of_compactSpace _)
  have cGC (x : M) :
      D.laplacian (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x =
        2 * (∑ i, ∑ j, (D.k8 f x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) +
        2 * g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x) +
        D.aF x * g.inner x (D.gradient f x) (D.gradient f x) := by
    rw [D.d2w hf, D.dcv,
      ← D.aha]
    ring
  have hb := D.j4f hn
  simp_rw [cGC] at hb
  have hadd : Integrable (fun x =>
      2 * (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) +
      2 * g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x)) g.e6 :=
    (hh.const_mul 2).add (hd.const_mul 2)
  rw [integral_add hadd hr,
    integral_add (hh.const_mul 2) (hd.const_mul 2), integral_const_mul, integral_const_mul] at hb
  have alh := D.dkE (D.bBM hf) hf
    (HasCompactSupport.of_compactSpace _)
  simp only [← pow_two] at alh
  linarith
theorem zkz (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    (∫ x, D.aF x * g.inner x (D.gradient f x) (D.gradient f x)
      ∂g.e6) ≤ ∫ x, (D.laplacian f x) ^ 2 ∂g.e6 := by
  have hl := ((D.bBM hf).pow 2).continuous.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hh := (D.g8z hf).continuous.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) := D.nSv f x
  norm_num only [Nat.cast_ofNat] at hpoint
  have hi := integral_mono hl (hh.const_mul 2) hpoint
  rw [integral_const_mul] at hi
  have heq := D.zkD hf
  linarith
end PoincareMT.aO
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.a9f
variable {M : Type*} [Qc M] [Qi M] [Qp M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] {g : RiemannianMetric 2 M}
noncomputable def bMV (D : aO g) : ℝ :=
  (∫ x, D.aF x ∂g.e6) / g.e6.real Set.univ
noncomputable def bJM (D : aO g) : ℝ :=
  ∫ x, cvI (bMV D) (D.aF x) ∂g.e6
theorem lD4 (c : ℝ) (hc : 0 < c) :
    (ac3 g c hc).e6 = ENNReal.ofReal c • g.e6 := by
  rw [djz, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c),
    Real.sq_sqrt hc.le]
theorem zkg (D : aO g) (c : ℝ) (hc : 0 < c) :
    bMV (asA g D c hc) = c⁻¹ * bMV D := by
  unfold bMV
  rw [lD4 c hc]
  simp only [bnW, integral_smul_measure, integral_const_mul,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul, Measure.real, Measure.smul_apply,
    ENNReal.toReal_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
omit [Qc M] [Qi M] [Qp M] [T3Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M] in
theorem zkh (a r x : ℝ) (ha : a ≠ 0) :
    cvI (a * r) (a * x) = a * cvI r x := by
  unfold cvI
  rw [mul_div_mul_left _ _ ha]
  ring
theorem zki (D : aO g) (c : ℝ) (hc : 0 < c) :
    bJM (asA g D c hc) = bJM D := by
  unfold bJM
  rw [zkg, lD4 c hc]
  simp only [bnW,
    zkh c⁻¹ _ _ (inv_ne_zero hc.ne'), integral_smul_measure,
    integral_const_mul, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
section Compact
variable [CompactSpace M] [Nonempty M]
theorem j4d : 0 < g.e6.real Set.univ := by
  let : g.e6.IsOpenPosMeasure := g.b9a
  exact ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos _ Set.univ_nonempty))
    (measure_ne_top _ _)
theorem j4e (D : aO g) :
    (∫ x, D.aF x ∂g.e6) =
      bMV D * g.e6.real Set.univ := by
  rw [bMV, div_mul_cancel₀ _ (ne_of_gt (j4d (g := g)))]
theorem gM6 (D : aO g)
    (hpos : ∀ x, 0 < D.aF x) : 0 < bMV D := by
  let : g.e6.IsOpenPosMeasure := g.b9a
  have hi := D.ayr.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero
    D.ayr hi (fun x => (hpos x).le)
    (ne_of_gt (hpos (Classical.arbitrary M)))) (j4d (g := g))
theorem zkj (D : aO g)
    (hpos : ∀ x, 0 < D.aF x) : 0 ≤ bJM D :=
  zkk g (gM6 D hpos) hpos
theorem zkl (D : aO g)
    (hpos : ∀ x, 0 < D.aF x) :
    bJM D = 0 ↔ ∀ x, D.aF x = bMV D :=
  zkm g D.ayr
    (gM6 D hpos) hpos
theorem zkn (D : aO g)
    (hpos : ∀ x, 0 < D.aF x) :
    bJM D = ∫ x, D.aF x *
      Real.log (D.aF x / bMV D) ∂g.e6 := by
  have hR := D.ayr
  have hr := gM6 D hpos
  have hlog := (hR.div_const (bMV D)).log
    (fun x => ne_of_gt (div_pos (hpos x) hr))
  have hiR := hR.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hiL : Integrable (fun x => D.aF x *
      Real.log (D.aF x / bMV D)) g.e6 :=
    (hR.mul hlog).integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have f2m : Integrable (fun x => D.aF x *
      Real.log (D.aF x / bMV D) - D.aF x)
      g.e6 := hiL.sub hiR
  unfold bJM cvI
  rw [integral_add f2m (integrable_const (bMV D)),
    integral_sub hiL hiR,
    integral_const, smul_eq_mul, j4e D]
  ring
end Compact
end PoincareMT.a9f
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
variable {M : Type*} [Qc M] [Qi M] [Qp M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem zkR
    (F : bY 2 M J) {t : ℝ} (ht : t ∈ interior J)
    {u : ℝ → M → ℝ}
    (hu : ∀ s ∈ interior J, ∀ y : M,
      Ql (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (s, y))
    (e : Qf (Qa ℝ (Fin 2)) M)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {K L : Set (Qa ℝ (Fin 2))}
    (hK : MeasurableSet K) (hL : Qm L) (hKL : K ⊆ L) (hLe : L ⊆ e.source) :
    Ja (fun s => ∫ y in e '' K, u s y ∂(F.metric s).e6)
      (∫ y in e '' K, deriv (fun s => u s y) t -
        (F.connection t).aF y * u t y ∂(F.metric t).e6) t := by
  have hus (s : ℝ) (hs : s ∈ interior J) : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu s hs x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hdt : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => deriv (fun s => u s x) t) := by
    intro x
    exact (Poincare.Manifold.cNZ (hu t ht x)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hw : Qq (fun x => deriv (fun s => u s x) t -
      (F.connection t).aF x * u t x) :=
    hdt.continuous.sub ((F.connection t).ayr.mul (hus t ht).continuous)
  have heD : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hd := F.zkS ht hu e hK hL hKL
    (fun x hx => he.contMDiffAt (e.open_source.mem_nhds (hLe hx)))
    (fun x hx => heD.mfderiv_injective (hLe hx))
  have hfun : (fun s => ∫ y in e '' K, u s y ∂(F.metric s).e6) =ᶠ[𝓝 t]
      (fun s => ∫ x in K, u s (e x) * (F.metric s).zR e x) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact (F.metric s).jLO
      e he hei hK (hKL.trans hLe) (hus s hs).continuous.continuousOn
  apply (hd.congr_of_eventuallyEq hfun).congr_deriv
  exact ((F.metric t).jLO e he hei
    hK (hKL.trans hLe) hw.continuousOn).symm
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
open Set Filter
universe u
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem zk6 (D : aO g)
    {f a : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 f)
    (ha : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ a)
    (aze : ∀ x, ∀ v w : Qb (𝓡 n) x,
      D.k8 f x v w = a x * g.inner x v w) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
  intro p
  let c := extChartAt (𝓡 n) p
  have hc : IsOpen c.target := isOpen_extChartAt_target p
  have hpc : c p ∈ c.target := mem_extChartAt_target p
  have hcs : Qn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p
  have a6y (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p) hy)
  have hpos : ∀ y ∈ c.target, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < g.c7 c.symm y v v := by
    intro y hy v hv
    change 0 < g.inner (c.symm y)
      (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)
    apply g.pos
    intro hz
    exact hv ((a6y y hy).injective (by simpa using hz))
  obtain ⟨gE, DE, V, hV, hpV, hVc, d7⟩ := RiemannianMetric.aIZ hc hpc
    (g.c7 c.symm) (g.apf p)
    (fun y _ v w => g.symm (c.symm y) _ _) hpos
  have hfcomp : Qk ℝ 2 (f ∘ c.symm) V := by
    intro y hy
    exact ((hf (c.symm y)).comp y
      ((hcs.contMDiffAt (hc.mem_nhds (hVc hy))).of_le
        (by norm_cast : (2 : ℕ∞ω) ≤ ∞))).contDiffAt.contDiffWithinAt
  have gDd : Qk ℝ ∞ (a ∘ c.symm) V := by
    intro y hy
    exact ((ha (c.symm y)).comp y
      (hcs.contMDiffAt (hc.mem_nhds (hVc hy)))).contDiffAt.contDiffWithinAt
  have heq (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (v w : Qb (𝓡 n) y) :
      gE.inner y v w = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y w) := by
    change gE.jd y v w = _
    rw [d7 y hy]
    rfl
  have mmj : ∀ y ∈ V, ∀ v w,
      DE.k8 (f ∘ c.symm) y v w = (a ∘ c.symm) y * gE.inner y v w := by
    intro y hy v w
    have hnat := DE.gMU D
      (hcs.contMDiffAt (hc.mem_nhds (hVc hy)))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => a6y z (hVc hz))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => heq z hz)
      (hf (c.symm y)) v w
    rw [hnat, aze, ← heq y hy v w]
    rfl
  have hs := DE.zla hV hfcomp gDd mmj
  rw [contMDiffAt_iff_source]
  simpa only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
    (hs.contDiffAt (hV.mem_nhds hpV)).contMDiffAt
end PoincareMT.aO
namespace PoincareMT.akq
end PoincareMT.akq
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
open Set
open scoped ContDiff Manifold Topology InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
open Barrier
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vMc {g : ℝ → RiemannianMetric n M}
    (conn : ∀ t, aO (g t)) (α : M)
    {rho lam Lam H₀ : ℝ} (a : ℝ)
    (jD : 0 < rho) (aq3 : 0 < lam) (cPU : lam ≤ Lam) (hH₀ : 0 ≤ H₀)
    {gamma : ℝ → Qa ℝ (Fin n)} {t : ℝ} {velocity : Qa ℝ (Fin n)}
    (hg : Ja gamma velocity t) {x : M}
    (hx : x ∈ (chartAt (Qa ℝ (Fin n)) α).source)
    (hbounds : 0 < bAH rho (gamma t) (extChartAt (𝓡 n) α x) →
      lam * ‖extChartAt (𝓡 n) α x - gamma t‖ ^ 2 ≤
          cuk (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) ∧
        cuk (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) ≤
          Lam * ‖extChartAt (𝓡 n) α x - gamma t‖ ^ 2 ∧
        eRc (g t) α (extChartAt (𝓡 n) α x) +
          fiL (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) +
          ⟪extChartAt (𝓡 n) α x - gamma t, velocity⟫_ℝ ≤ H₀) :
    deriv (eut α rho (dCM rho lam Lam H₀) a gamma x) t ≤
      (conn t).laplacian
        (fun z => eut α rho (dCM rho lam Lam H₀) a gamma z t)
        x := by
  apply sub_nonneg.mp
  rw [vL8 conn α rho (dCM rho lam Lam H₀) a hg hx]
  apply mul_nonneg (Real.exp_pos _).le
  let s := bAH rho (gamma t) (extChartAt (𝓡 n) α x)
  let Q := cuk (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t)
  let J := eRc (g t) α (extChartAt (𝓡 n) α x) +
    fiL (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) +
    ⟪extChartAt (𝓡 n) α x - gamma t, velocity⟫_ℝ
  change 0 ≤ dCM rho lam Lam H₀ * expNegInvGlue s +
    4 * euu s * Q - 2 * doJ s * J
  by_cases hs : 0 < s
  · obtain ⟨hlo, hhi, hJ⟩ := hbounds hs
    have ij3 : s ≤ rho ^ 2 := by dsimp [s, bAH]; nlinarith [sq_nonneg ‖extChartAt (𝓡 n) α x - gamma t‖]
    have hr2 : ‖extChartAt (𝓡 n) α x - gamma t‖ ^ 2 = rho ^ 2 - s := by
      dsimp [s, bAH]
      ring
    have hcoef := vMI jD aq3 cPU hH₀
      hs ij3 hr2 hlo hhi hJ
    have kPI : 0 ≤ dCM rho lam Lam H₀ +
        4 * Q * s⁻¹ ^ 4 - 8 * Q * s⁻¹ ^ 3 - 2 * J * s⁻¹ ^ 2 := by
      simpa only [div_eq_mul_inv, inv_pow] using hcoef
    have hid : dCM rho lam Lam H₀ * expNegInvGlue s +
        4 * euu s * Q - 2 * doJ s * J =
        (dCM rho lam Lam H₀ +
          4 * Q * s⁻¹ ^ 4 - 8 * Q * s⁻¹ ^ 3 - 2 * J * s⁻¹ ^ 2) *
            expNegInvGlue s := by
      unfold doJ euu
      ring
    rw [hid]
    exact mul_nonneg kPI (expNegInvGlue.nonneg _)
  · have hz := expNegInvGlue.zero_of_nonpos (le_of_not_gt hs)
    simp [doJ, euu, hz]
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vMh (g : RiemannianMetric n M) (p : M)
    (y d : Qa ℝ (Fin n)) (c : ℝ) :
    cuk g p y (c • d) = c ^ 2 * cuk g p y d := by
  simp only [cuk, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem o25 (g : RiemannianMetric n M) (p : M)
    (y d : Qa ℝ (Fin n)) :
    cuk g p y d = ⟪d, (cgN g p y).inverse (innerSL ℝ d)⟫_ℝ := by
  have ays : innerSL ℝ d = ∑ i, d i • EuclideanSpace.proj i := by
    ext w
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      PiLp.proj_apply, mul_comm]
  rw [ays, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, inner_smul_right, EuclideanSpace.inner_basisFun_real, mul_comm]
theorem vMi (g : RiemannianMetric n M) (p : M)
    {y d : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) p).target) (hd : d ≠ 0) :
    0 < cuk g p y d := by
  let B := cgN g p y
  let w := B.inverse (innerSL ℝ d)
  have hi : B.IsInvertible := g.aDh p hy
  have hw : w ≠ 0 := by
    intro hz
    have ays : innerSL ℝ d = 0 := by
      rw [← hi.self_apply_inverse (innerSL ℝ d)]
      change B w = 0
      rw [hz, map_zero]
    have hzero : inner ℝ d d = 0 := by
      have h := congrArg (fun L => L d) ays
      simpa using h
    exact hd ((inner_self_eq_zero).mp hzero)
  have hinv : (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have hv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm y w ≠ 0 := by
    intro hz
    apply hw
    apply hinv.injective
    rw [map_zero]
    exact hz
  have hp := g.pos ((extChartAt (𝓡 n) p).symm y) _ hv
  change 0 < B w w at hp
  have heq : B w w = inner ℝ d w := by
    exact congrArg (fun L => L w) (hi.self_apply_inverse (innerSL ℝ d))
  rw [heq] at hp
  simpa only [o25, w, B] using hp
theorem vMj
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : UniqueDiffOn ℝ J) (p : M)
    {K : Set (ℝ × Qa ℝ (Fin n))} (hK : Qm K)
    (hKU : K ⊆ J ×ˢ (extChartAt (𝓡 n) p).target)
    {gamma : ℝ → Qa ℝ (Fin n)} (kN : Qy ℝ ∞ gamma) :
    ∃ lam Lam H₀ : ℝ, 0 < lam ∧ lam ≤ Lam ∧ 0 ≤ H₀ ∧
      (∀ z ∈ K, ∀ d : Qa ℝ (Fin n),
        lam * ‖d‖ ^ 2 ≤ cuk (g z.1) p z.2 d ∧
          cuk (g z.1) p z.2 d ≤ Lam * ‖d‖ ^ 2) ∧
      ∀ z ∈ K, eRc (g z.1) p z.2 +
        fiL (g z.1) p z.2 (z.2 - gamma z.1) +
        ⟪z.2 - gamma z.1, deriv gamma z.1⟫_ℝ ≤ H₀ := by
  have hi := (o26 hg p).continuousOn.mono hKU
  have hb := (vMk hg hJ p).continuousOn.mono hKU
  let E := Qa ℝ (Fin n)
  let S := sphere (0 : E) 1
  let Q := fun z : (ℝ × E) × E => cuk (g z.1.1) p z.1.2 z.2
  have hKS : Qm (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
  have hQc : Qr Q (K ×ˢ S) := by
    have hi' : Qr
        (fun z : (ℝ × E) × E => (cgN (g z.1.1) p z.1.2).inverse)
        (K ×ˢ S) :=
      hi.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    simp only [Q, o25]
    exact continuous_snd.continuousOn.inner
      (hi'.clm_apply ((innerSL ℝ).continuous.comp continuous_snd).continuousOn)
  obtain ⟨lam, aq3, hmin⟩ := hKS.exists_forall_le' hQc (a := 0) (by
    intro z hz
    apply vMi (g z.1.1) p (hKU hz.1).2
    have hn : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    intro hzero
    simp [hzero] at hn)
  obtain ⟨B, hmax⟩ := (hKS.image_of_continuousOn hQc).bddAbove
  have hd : Qq (fun z : ℝ × E => z.2 - gamma z.1) :=
    continuous_snd.sub (kN.continuous.comp continuous_fst)
  let F := fun z : ℝ × E => eRc (g z.1) p z.2 +
    fiL (g z.1) p z.2 (z.2 - gamma z.1) +
    ⟪z.2 - gamma z.1, deriv gamma z.1⟫_ℝ
  have hFc : Qr F K := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.inner (hi.clm_apply continuousOn_const)
    · exact (hd.continuousOn.inner hb).neg
    · exact (hd.inner ((kN.continuous_deriv (by simp)).comp continuous_fst)).continuousOn
  obtain ⟨H₁, hH₁⟩ := (hK.image_of_continuousOn hFc).bddAbove
  refine ⟨lam, max B lam, max H₁ 0, aq3, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro z hz d
    by_cases hd0 : d = 0
    · subst d
      simp [cuk]
    · let η := ‖d‖⁻¹ • d
      have hη : η ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hd0)
      have jg : ‖d‖ • η = d := smul_inv_smul₀ (norm_ne_zero_iff.mpr hd0) d
      have hhom : cuk (g z.1) p z.2 d =
          ‖d‖ ^ 2 * cuk (g z.1) p z.2 η := by
        rw [← vMh, jg]
      have hlo := mul_le_mul_of_nonneg_left (hmin (z, η) ⟨hz, hη⟩) (sq_nonneg ‖d‖)
      have hup : Q (z, η) ≤ max B lam :=
        (hmax (mem_image_of_mem Q (show (z, η) ∈ K ×ˢ S from ⟨hz, hη⟩))).trans
          (le_max_left _ _)
      have vMl := mul_le_mul_of_nonneg_left hup (sq_nonneg ‖d‖)
      constructor
      · simpa only [Q, hhom, mul_comm] using hlo
      · simpa only [Q, hhom, mul_comm] using vMl
  · intro z hz
    exact (hH₁ (mem_image_of_mem F hz)).trans (le_max_left _ _)
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (contMDiffOn_flow_curvatureDerivativeEnergy)
end PoincareMT.M04
namespace PoincareMT.M13
export PoincareMT.Homothety (b4U)
end PoincareMT.M13
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private theorem izZ
    {A : l5.{u}} (C : aAY A)
    {y : A.carrier} (hy : y ∈ Set.range C.inclusion) :
    C.inclusion (C.inverse y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact congrArg C.inclusion (C.tA x)
noncomputable def pUx
    {A B : l5.{u}}
    (P : aAY A) (Q : aAY B)
    (d : Jc (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (yI : ∀ x, d (P.inclusion x) ∈ Set.range Q.inclusion)
    (aEm : ∀ y, d.symm (Q.inclusion y) ∈ Set.range P.inclusion) :
    Jc (𝓡 3) (𝓡 3) P.carrier.carrier Q.carrier.carrier ∞ := by
  let f : P.carrier.carrier → Q.carrier.carrier := fun x =>
    Q.inverse (d (P.inclusion x))
  let g : Q.carrier.carrier → P.carrier.carrier := fun y =>
    P.inverse (d.symm (Q.inclusion y))
  have hf : Qg (𝓡 3) (𝓡 3) ∞ f := by
    rw [← contMDiffOn_univ]
    exact Q.yF.comp
      (d.contMDiff.comp P.aBh).contMDiffOn (fun x _ => yI x)
  have hg : Qg (𝓡 3) (𝓡 3) ∞ g := by
    rw [← contMDiffOn_univ]
    exact P.yF.comp
      (d.symm.contMDiff.comp Q.aBh).contMDiffOn
      (fun y _ => aEm y)
  refine {
    contMDiff_toFun := hf
    contMDiff_invFun := hg
    toEquiv := {
      toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_ } }
  · intro x
    change P.inverse (d.symm (Q.inclusion (Q.inverse (d (P.inclusion x))))) = x
    rw [izZ Q (yI x)]
    simp only [d.symm_apply_apply]
    exact P.tA x
  · intro y
    change Q.inverse (d (P.inclusion (P.inverse (d.symm (Q.inclusion y))))) = y
    rw [izZ P (aEm y)]
    simp only [d.apply_symm_apply]
    exact Q.tA y
theorem x8i
    {A B : l5.{u}}
    (P : aAY A) (Q : aAY B)
    (d : Jc (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (yI : ∀ x, d (P.inclusion x) ∈ Set.range Q.inclusion)
    (aEm : ∀ y, d.symm (Q.inclusion y) ∈ Set.range P.inclusion)
    (x : P.carrier.carrier) :
    Q.inclusion (pUx P Q d yI aEm x) =
      d (P.inclusion x) :=
  izZ Q (yI x)
theorem x8j
    {A B : l5.{u}} {V : Set B.carrier}
    (R : ak4 A B univ V)
    (Q : aAY B) (hQ : Set.range Q.inclusion = V) :
    ∃ e : Jc (𝓡 3) (𝓡 3) A.carrier Q.carrier.carrier ∞,
      ∀ x, Q.inclusion (e x) = R.map x := by
  have yI (x : A.carrier) : R.map x ∈ range Q.inclusion := by
    rw [hQ]
    exact R.aoi.subset ⟨x, mem_univ _, rfl⟩
  have c3d (y : Q.carrier.carrier) : Q.inclusion y ∈ V :=
    hQ ▸ mem_range_self y
  let f : A.carrier → Q.carrier.carrier := fun x => Q.inverse (R.map x)
  let g : Q.carrier.carrier → A.carrier := fun y => R.inverse (Q.inclusion y)
  have hf : Qg (𝓡 3) (𝓡 3) ∞ f := by
    rw [← contMDiffOn_univ]
    exact Q.yF.comp R.agA (fun x _ => yI x)
  have hg : Qg (𝓡 3) (𝓡 3) ∞ g := by
    rw [← contMDiffOn_univ]
    exact R.yF.comp Q.aBh.contMDiffOn (fun y _ => c3d y)
  let e : Jc (𝓡 3) (𝓡 3) A.carrier Q.carrier.carrier ∞ := {
    contMDiff_toFun := hf
    contMDiff_invFun := hg
    toEquiv := {
      toFun := f
      invFun := g
      left_inv := fun x => by
        change R.inverse (Q.inclusion (Q.inverse (R.map x))) = x
        rw [izZ Q (yI x)]
        exact R.tA (mem_univ x)
      right_inv := fun y => by
        change Q.inverse (R.map (R.inverse (Q.inclusion y))) = y
        rw [R.z7 (c3d y)]
        exact Q.tA y } }
  exact ⟨e, fun x => izZ Q (yI x)⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (contMDiffOn_flow_curvatureDerivativeEnergy)
end PoincareMT.M04
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyF)
end PoincareMT.Proofs.M03
end
