/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import PoincareCore.Part053
import PoincareCore.Part056
import PoincareCore.Part054
import PoincareCore.Part055
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => HasCompactSupport
local notation:max "Qg" => IsManifold
local notation:max "Qh" => HasDerivWithinAt
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContDiff
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => TendstoUniformlyOn
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => IntervalIntegrable
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => NormedSpace
local notation:max "Qv" => LocallyCompactSpace
local notation:max "Qw" => MetricSpace
local notation:max "Qx" => CompleteSpace
local notation:max "Qy" => LipschitzWith
local notation:max "Qz" => IsContinuousRiemannianBundle
local notation:max "Ja" => Continuous
local notation:max "Jb" => BorelSpace
local notation:max "Jc" => IsLocalDiffeomorphOn
local notation:max "Jd" => HasFDerivAt
local notation:max "Je" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qb X]
private theorem aeSE
    {I : Type v} (U : I → Set X) (n : Nat)
    {c : (zY X).X n} (hc : c ∈ awu U n) :
    ∀ s ∈ (aCU X n c).support,
      d2a U s := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨s, rfl⟩ t ht
    have hts : t = s.val := by
      rw [b7J,
        Finsupp.mem_support_iff] at ht
      by_contra hne
      exact ht (Finsupp.single_eq_of_ne hne)
    simpa [hts] using s.property
  · intro t ht
    have ht' : (aCU X n (0 : (zY X).X n)) t ≠ 0 :=
      Finsupp.mem_support_iff.mp ht
    exact False.elim (ht' (by simp))
  · intro x y hx hy hxs hys t ht
    by_cases hxt : t ∈ (aCU X n x).support
    · exact hxs t hxt
    · by_cases hyt : t ∈ (aCU X n y).support
      · exact hys t hyt
      · exfalso
        apply (Finsupp.mem_support_iff.mp ht)
        rw [map_add]
        have hx0 : (aCU X n x) t = 0 := by
          by_contra hx0
          exact hxt (Finsupp.mem_support_iff.mpr hx0)
        have hy0 : (aCU X n y) t = 0 := by
          by_contra hy0
          exact hyt (Finsupp.mem_support_iff.mpr hy0)
        change (aCU X n x) t +
          (aCU X n y) t = 0
        rw [hx0, hy0, add_zero]
  · intro a x hx hxs t ht
    by_cases hxt : t ∈ (aCU X n x).support
    · exact hxs t hxt
    · exfalso
      apply (Finsupp.mem_support_iff.mp ht)
      have hx0 : (aCU X n x) t = 0 := by
        by_contra hx0
        exact hxt (Finsupp.mem_support_iff.mpr hx0)
      have jU := congrArg (fun q => q t)
        ((aCU X n).map_smul a x)
      rw [jU]
      exact (by simpa only [Finsupp.smul_apply, smul_zero] using
        congrArg (fun q : ULift.{u} Int => a • q) hx0)
theorem slr
    {A B : Set X} (hAB : A ⊆ B) (n : Nat)
    (c : (zY B).X n)
    (hc : ∀ s ∈ (aCU B n c).support,
      Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).comp s) ⊆ A) :
    ∃ d : (zY A).X n,
      (aCF hAB).f n d = c := by
  let fB : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iB := ahU B
  let cB := iB.f n c
  have hf : Function.Injective (fun s : C(anC n, B) => fB.comp s) := by
    intro s t h
    ext z
    exact congrArg (fun q : C(anC n, X) => q z) h
  have jU := nJR fB n c
  have aae : ∀ t ∈ (aCU X n cB).support,
      Set.range t ⊆ A := by
    change ∀ t ∈ (aCU X n
      ((aju.map (TopCat.ofHom fB)).f n c)).support,
      Set.range t ⊆ A
    rw [jU]
    intro t ht
    obtain ⟨s, rfl⟩ :=
      Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp ht)
    have hs : s ∈ (aCU B n c).support := by
      have heq := Finsupp.mapDomain_apply hf
        (aCU B n c) s
      rw [Finsupp.mem_support_iff]
      rw [← heq]
      exact Finsupp.mem_support_iff.mp ht
    exact hc s hs
  obtain ⟨d, hd⟩ :=
    (cd0 A n cB).mpr aae
  refine ⟨d, ?_⟩
  let := cNN B
  apply (ModuleCat.mono_iff_injective ((ahU B).f n)).mp inferInstance
  have hcomp := congrArg (fun f => f.f n)
    (c6Q hAB)
  have hcomp' := congrArg (fun f => f d) hcomp
  change (ahU B).f n
      ((aCF hAB).f n d) =
    (ahU A).f n d at hcomp'
  exact hcomp'.trans (hd.trans rfl)
theorem aeSF
    {X : Type u} [Qb X]
    {I : Type v} [Nonempty I] (U : I → Set X)
    (hdir : Directed (fun A B : Set X => A ⊆ B) U)
    (s : Finset I) : ∃ j, ∀ i ∈ s, U i ⊆ U j := by
  classical
  let i0 : I := Classical.choice (inferInstance : Nonempty I)
  induction s using Finset.induction_on with
  | empty => exact ⟨i0, by simp⟩
  | @insert i s hi ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, ?_⟩
      intro l hl
      simp only [Finset.mem_insert] at hl
      rcases hl with rfl | hl
      · exact hik
      · exact (hj l hl).trans hjk
def cqB
    {I : Type v} (U : I → Set X) (i : I) :
    C(U i, ⋃ j, U j) :=
  ⟨fun x => ⟨x.1, mem_iUnion.mpr ⟨i, x.2⟩⟩,
    continuous_subtype_val.subtype_mk (fun x => mem_iUnion.mpr ⟨i, x.property⟩)⟩
def g5n
    {I : Type v} (U : I → Set X) (i : I) (n : Nat) :
    ayQ (U i) n ⟶ ayQ (⋃ j, U j) n :=
  homologyMap (aju.map
    (TopCat.ofHom (cqB U i))) n
theorem aeSG
    {I : Type v} (U : I → Set X) (i : I) (n : Nat) :
    g5n U i n =
      homologyMap (aCF (show U i ⊆ ⋃ j, U j from
        fun x hx => show x ∈ ⋃ j, U j from mem_iUnion.mpr ⟨i, hx⟩)) n := by
  change homologyMap (aju.map
      (cEg (show U i ⊆ ⋃ j, U j from
        fun x hx => mem_iUnion.mpr ⟨i, hx⟩))) n = _
  rfl
theorem nJS
    {I : Type v} [Nonempty I] (U : I → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (fun A B : Set X => A ⊆ B) U)
    (n : Nat) (a : ayQ (⋃ i, U i) n) :
    ∃ i, ∃ b : ayQ (U i) n,
      g5n U i n b = a := by
  let B : Set X := ⋃ i, U i
  let W : I → Set B := fun i => (Subtype.val : B → X) ⁻¹' U i
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    exact (hU i).preimage continuous_subtype_val
  have b2P : (⋃ i, W i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective ((zY B).homologyπ n)).mp inferInstance a
  let c := (zY B).iCycles n z
  obtain ⟨k, hk⟩ := nJT W hW b2P n c
  let S := jc4 B k
  let c' := S.f n c
  have bAO : c' ∈ awu W n := by
    exact hk
  have cQ := aeSE W n bAO
  classical
  let T := (aCU B n c').support
  choose i hi using fun s : T => cQ s.1 s.2
  let inds : Finset I := T.attach.image i
  obtain ⟨j, hj⟩ := aeSF U hdir inds
  have hcj : ∀ s ∈ (aCU B n c').support,
      Set.range ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).comp s) ⊆ U j := by
    intro s hs
    let q : T := ⟨s, hs⟩
    have hq : U (i q) ⊆ U j := hj (i q) (by
      change i q ∈ T.attach.image i
      exact Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩)
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    exact hq (hi q ⟨z, rfl⟩)
  obtain ⟨d, hd⟩ := slr
    (show U j ⊆ B from fun x hx => mem_iUnion.mpr ⟨j, hx⟩) n c' hcj
  have hdc : (zY B).d n ((ComplexShape.down Nat).next n) c' = 0 := by
    have bap := congrArg (fun f => f c)
      (S.comm n ((ComplexShape.down Nat).next n))
    have hc0 : (zY B).d n ((ComplexShape.down Nat).next n) c = 0 := by
      exact congrArg (fun f => f z)
        ((zY B).iCycles_d n ((ComplexShape.down Nat).next n))
    change (zY B).d n ((ComplexShape.down Nat).next n) (S.f n c) =
      S.f ((ComplexShape.down Nat).next n)
        ((zY B).d n ((ComplexShape.down Nat).next n) c) at bap
    rw [hc0, map_zero] at bap
    exact bap
  have hdd : (zY (U j)).d n ((ComplexShape.down Nat).next n) d = 0 := by
    let hJB : U j ⊆ B := fun x hx => mem_iUnion.mpr ⟨j, hx⟩
    apply fBK hJB ((ComplexShape.down Nat).next n)
    have hcomm := congrArg (fun q => q d)
      ((aCF hJB).comm n ((ComplexShape.down Nat).next n))
    change (zY B).d n ((ComplexShape.down Nat).next n)
      ((aCF hJB).f n d) =
      (aCF hJB).f ((ComplexShape.down Nat).next n)
      ((zY (U j)).d n ((ComplexShape.down Nat).next n) d) at hcomm
    rw [hd, hdc] at hcomm
    rw [map_zero]
    exact hcomm.symm
  let zj : (zY (U j)).cycles n :=
    (zY (U j)).sc n |>.cyclesMk d (by
      change (zY (U j)).d n ((ComplexShape.down Nat).next n) d = 0
      simpa only [ChainComplex.next] using hdd)
  let hJB : U j ⊆ B := fun x hx => mem_iUnion.mpr ⟨j, hx⟩
  let zj' : (zY B).cycles n :=
    HomologicalComplex.cyclesMap (aCF hJB) n zj
  have hzj : (zY B).homologyπ n zj' =
      (g5n U j n)
        ((zY (U j)).homologyπ n zj) := by
    exact (congrArg (fun f => f zj)
      (HomologicalComplex.homologyπ_naturality
        (φ := aCF hJB) (i := n))).symm
  have aeSH : zj' = HomologicalComplex.cyclesMap S n z := by
    apply (ModuleCat.mono_iff_injective ((zY B).iCycles n)).mp inferInstance
    have aOM : (zY (U j)).iCycles n zj = d :=
      ((zY (U j)).sc n).i_cyclesMk d _
    have hi := congrArg (fun q => q zj)
      (HomologicalComplex.cyclesMap_i (aCF hJB) n)
    have dlQ := congrArg (fun q => q z)
      (HomologicalComplex.cyclesMap_i S n)
    change (zY B).iCycles n zj' =
      (aCF hJB).f n ((zY (U j)).iCycles n zj) at hi
    rw [aOM, hd] at hi
    exact hi.trans dlQ.symm
  have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
    simpa only [HomologicalComplex.homologyMap_id] using
      (kEO B k).homologyMap_eq n |>.symm
  have hsub : (zY B).homologyπ n
      ((zY B).cyclesMap S n z) =
      (zY B).homologyπ n z := by
    have he := congrArg (fun f => f z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm
  have alR : (zY B).homologyπ n zj' = a := by
    rw [aeSH, hsub]
    exact hz
  refine ⟨j, (zY (U j)).homologyπ n zj, ?_⟩
  exact hzj.symm.trans alR
theorem slu
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v w
namespace Poincare.Topology
attribute [local instance 2000] Submodule.module
variable {X : Type u} [Qb X]
theorem nKA {I : Type v} {J : Type w}
    (U : I → Set X) (V : J → Set X) (h : ∀ i, ∃ j, U i ⊆ V j) (n : Nat) :
    awu U n ≤ awu V n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  apply sml
  obtain ⟨i, hi⟩ := s.property
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, hi.trans hj⟩
theorem smm (U K : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (aPl U Kᶜ) (p + q))
    (phi : (azc Kᶜ).X q) :
    aMR p q c ((ao1 (agk Kᶜ)).f q phi) ∈
      LinearMap.range ((ahU U).f p).hom := by
  rw [kEQ] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
  rw [← hab, map_add, LinearMap.add_apply,
    g5t Kᶜ p q b hb, add_zero]
  exact aeT2 U p q a ha _
def smo (U : Set X) (n : Nat) :
    (zY U).X n ≃ₗ[Int]
      LinearMap.range ((ahU U).f n).hom := by
  let := cNN U
  exact LinearEquiv.ofInjective ((ahU U).f n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
def bHu (U K : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (aPl U Kᶜ) (p + q)) :
    (azc Kᶜ).X q →ₗ[Int] (zY U).X p :=
  (smo U p).symm.toLinearMap.comp
    (((aMR p q c).comp
      ((ao1 (agk Kᶜ)).f q).hom).codRestrict
        (LinearMap.range ((ahU U).f p).hom)
          (smm U K p q c hc))
theorem eGM (U K : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ awu (aPl U Kᶜ) (p + q))
    (phi : (azc Kᶜ).X q) :
    (ahU U).f p (bHu U K p q c hc phi) =
      aMR p q c ((ao1 (agk Kᶜ)).f q phi) := by
  exact congrArg Subtype.val ((smo U p).apply_symm_apply
    ⟨_, smm U K p q c hc phi⟩)
abbrev cXT (U K V L : Set X) : Bool × Bool → Set X :=
  fun i => aPl U Kᶜ i.1 ∩ aPl V Lᶜ i.2
theorem g5y (U K V L : Set X) (n : Nat) :
    awu (cXT U K V L) n ≤
      awu (aPl U Kᶜ) n :=
  nKA (cXT U K V L)
    (aPl U Kᶜ) (fun i => ⟨i.1, Set.inter_subset_left⟩) n
theorem g5z (U K V L : Set X) (n : Nat) :
    awu (cXT U K V L) n ≤
      awu (aPl V Lᶜ) n :=
  nKA (cXT U K V L)
    (aPl V Lᶜ) (fun i => ⟨i.2, Set.inter_subset_right⟩) n
theorem dLR (U K V L : Set X) (n : Nat) :
    awu (cXT U K V L) n ≤
      awu (aPl (U ∩ V) (K ∩ L)ᶜ) n := by
  apply nKA
  rintro ⟨i, j⟩
  cases i <;> cases j
  · exact ⟨false, fun _ hx h => hx.1 h.1⟩
  · exact ⟨false, fun _ hx h => hx.1 h.1⟩
  · exact ⟨false, fun _ hx h => hx.2 h.2⟩
  · exact ⟨true, fun _ hx => hx⟩
theorem smp (U K V L : Set X)
    (hU : IsOpen U) (hK : IsClosed K) (hV : IsOpen V) (hL : IsClosed L)
    (i : Bool × Bool) : IsOpen (cXT U K V L i) := by
  rcases i with ⟨i, j⟩
  cases i <;> cases j
  · exact hK.isOpen_compl.inter hL.isOpen_compl
  · exact hK.isOpen_compl.inter hV
  · exact hU.inter hL.isOpen_compl
  · exact hU.inter hV
omit [Qb X] in
theorem smq (U K V L : Set X)
    (hK : K ⊆ U) (hL : L ⊆ V) :
    (⋃ i, cXT U K V L i) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hxK : x ∈ K
  · by_cases hxL : x ∈ L
    · exact ⟨(true, true), hK hxK, hL hxL⟩
    · exact ⟨(true, false), hK hxK, hxL⟩
  · by_cases hxL : x ∈ L
    · exact ⟨(false, true), hxK, hL hxL⟩
    · exact ⟨(false, false), hxK, hxL⟩
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
abbrev bpK (K : Set X) := ahz Kᶜ
abbrev aiG (K : Set X) (n : Nat) :=
  a2o Kᶜ n
def aP0 {K L : Set X} (h : K ⊆ L) :
    bpK L ⟶ bpK K :=
  aAK (Set.compl_subset_compl.mpr h)
@[reassoc (attr := simp)]
theorem bBa {K L : Set X} (h : K ⊆ L) :
    agk Lᶜ ≫ aP0 h =
      agk Kᶜ :=
  bnO _
@[reassoc (attr := simp)]
theorem dwI {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) :
    aP0 hLD ≫ aP0 hKL =
      aP0 (hKL.trans hLD) := by
  apply (cancel_epi (agk Dᶜ)).mp
  simp only [← Category.assoc, bBa]
def ahH {K L : Set X} (h : K ⊆ L) (n : Nat) :
    aiG L n ⟶ aiG K n :=
  homologyMap (aP0 h) n
@[reassoc (attr := simp)]
theorem dwH {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat) :
    ahH hLD n ≫ ahH hKL n =
      ahH (hKL.trans hLD) n := by
  rw [ahH, ahH,
    ← homologyMap_comp, dwI]
  rfl
def c6t {A B : Set X} (h : A = B) :
    ahz A ≅ ahz B :=
  eqToIso (congrArg ahz h)
@[reassoc (attr := simp)]
theorem ekT {A B : Set X} (h : A = B) :
    agk A ≫ (c6t h).hom =
      agk B := by
  subst B
  simp [c6t]
def b8H (K L : Set X) :
    bpK (K ∪ L) ⟶ bpK K ⊞ bpK L :=
  biprod.lift (aP0 (Set.subset_union_left : K ⊆ K ∪ L))
    (aP0 (Set.subset_union_right : L ⊆ K ∪ L))
def dLN (K L : Set X) :
    bpK K ⊞ bpK L ⟶
      bpK (K ∩ L) :=
  biprod.desc (aP0 (Set.inter_subset_left : K ∩ L ⊆ K))
    (-aP0 (Set.inter_subset_right : K ∩ L ⊆ L))
def b4a (K L : Set X) :
    cxO Kᶜ Lᶜ ⟶ bpK (K ∩ L) :=
  djj Kᶜ Lᶜ ≫ (c6t (Set.compl_inter K L).symm).hom
@[reassoc (attr := simp)]
theorem gjS (K L : Set X) :
    c6R Kᶜ Lᶜ ≫ b4a K L =
      aP0 (Set.inter_subset_left : K ∩ L ⊆ K) := by
  apply (cancel_epi (agk Kᶜ)).mp
  simp only [b4a, ← Category.assoc,
    gjP, bnO,
    ekT, bBa]
@[reassoc (attr := simp)]
theorem g4W (K L : Set X) :
    d2c Kᶜ Lᶜ ≫ b4a K L =
      aP0 (Set.inter_subset_right : K ∩ L ⊆ L) := by
  apply (cancel_epi (agk Lᶜ)).mp
  rw [← Category.assoc, e74,
    cdY, Category.assoc, gjS,
    bBa, bBa]
@[reassoc (attr := simp)]
theorem gjQ (K L : Set X) :
    bZo Kᶜ Lᶜ ≫ b4a K L =
      dLN K L := by
  apply biprod.hom_ext'
  · simp [bZo, dLN]
  · simp [bZo, dLN, Preadditive.neg_comp]
def cdZ (K L : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (b8H K L) (bZo Kᶜ Lᶜ) (by
    rw [b8H, bZo, biprod.lift_desc,
      Preadditive.comp_neg, ← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    apply (cancel_epi (agk (K ∪ L)ᶜ)).mp
    simp only [← Category.assoc, bBa,
      e74]
    rfl)
def g4Y (K L : Set X) :
    fBQ Kᶜ Lᶜ ≅ cdZ K L :=
  ShortComplex.isoMk (c6t (Set.compl_union K L).symm)
    (Iso.refl _) (Iso.refl _) (by
      change (c6t (Set.compl_union K L).symm).hom ≫
          b8H K L = cjU Kᶜ Lᶜ ≫ 𝟙 _
      rw [Category.comp_id]
      apply (cancel_epi (agk (Kᶜ ∩ Lᶜ))).mp
      apply biprod.hom_ext
      · simp only [Category.assoc, cjU,
          b8H, biprod.lift_fst, bnO]
        rw [← Category.assoc, ekT,
          bBa]
      · simp only [Category.assoc, cjU,
          b8H, biprod.lift_snd, bnO]
        rw [← Category.assoc, ekT,
          bBa]) (by
      simp [cdZ, fBQ])
theorem eGz (K L : Set X) :
    (cdZ K L).ShortExact :=
  ShortComplex.shortExact_of_iso (g4Y K L)
    (g4R Kᶜ Lᶜ)
def g4Z
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat) :
    (cxO Kᶜ Lᶜ).homology n ≅ aiG (K ∩ L) n := by
  let : IsIso (homologyMap (djj Kᶜ Lᶜ) n) :=
    fBS Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl n
  exact asIso (homologyMap (djj Kᶜ Lᶜ) n) ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (c6t (Set.compl_inter K L).symm)
theorem gjR
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat) :
    IsIso (homologyMap (b4a K L) n) := by
  let : IsIso (homologyMap (djj Kᶜ Lᶜ) n) :=
    fBS Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl n
  rw [b4a, homologyMap_comp]
  infer_instance
theorem ggY
    (C D : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat)
    {a b : (C ⊞ D).homology n}
    (h₁ : homologyMap (biprod.fst : C ⊞ D ⟶ C) n a =
      homologyMap (biprod.fst : C ⊞ D ⟶ C) n b)
    (h₂ : homologyMap (biprod.snd : C ⊞ D ⟶ D) n a =
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) : a = b := by
  have ht : homologyMap (biprod.fst : C ⊞ D ⟶ C) n ≫ homologyMap biprod.inl n +
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n ≫ homologyMap biprod.inr n = 𝟙 _ := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod.total, homologyMap_id]
  have he : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n a) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n a) = a :=
    congrArg (fun f => f a) ht
  have hf : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n b) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) = b :=
    congrArg (fun f => f b) ht
  rw [h₁, h₂] at he
  exact he.symm.trans hf
@[simp]
theorem gjT (K L : Set X) (n : Nat) :
    homologyMap (b8H K L) n ≫ homologyMap biprod.fst n =
      ahH (Set.subset_union_left : K ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, b8H, biprod.lift_fst]
  rfl
@[simp]
theorem gjU (K L : Set X) (n : Nat) :
    homologyMap (b8H K L) n ≫ homologyMap biprod.snd n =
      ahH (Set.subset_union_right : L ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, b8H, biprod.lift_snd]
  rfl
theorem gfL
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (a : aiG K n) (b : aiG L n)
    (hab : ahH (Set.inter_subset_left : K ∩ L ⊆ K) n a =
      ahH (Set.inter_subset_right : K ∩ L ⊆ L) n b) :
    ∃ c : aiG (K ∪ L) n,
      ahH (Set.subset_union_left : K ⊆ K ∪ L) n c = a ∧
      ahH (Set.subset_union_right : L ⊆ K ∪ L) n c = b := by
  let C := bpK K
  let D := bpK L
  let v : (C ⊞ D).homology n :=
    homologyMap (biprod.inl : C ⟶ C ⊞ D) n a +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n b
  have hfst : homologyMap (biprod.fst : C ⊞ D ⟶ C) n v = a := by
    simp [v, ← ConcreteCategory.comp_apply, ← homologyMap_comp]
  have hsnd : homologyMap (biprod.snd : C ⊞ D ⟶ D) n v = b := by
    simp [v, ← ConcreteCategory.comp_apply, ← homologyMap_comp]
  have hv : homologyMap (bZo Kᶜ Lᶜ) n v = 0 := by
    let := gjR K L hK hL n
    apply (ModuleCat.mono_iff_injective (homologyMap (b4a K L) n)).mp
      inferInstance
    rw [map_zero, ← ConcreteCategory.comp_apply, ← homologyMap_comp,
      gjQ]
    simp only [v, map_add, ← ConcreteCategory.comp_apply, ← homologyMap_comp,
      dLN, biprod.inl_desc, biprod.inr_desc, homologyMap_neg]
    change (ahH (Set.inter_subset_left : K ∩ L ⊆ K) n).hom a +
      (-ahH (Set.inter_subset_right : K ∩ L ⊆ L) n).hom b = 0
    simpa only [ModuleCat.hom_neg, LinearMap.neg_apply, sub_eq_add_neg] using
      sub_eq_zero.mpr hab
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((eGz K L).homology_exact₂ n) v hv
  change aiG (K ∪ L) n at c
  change homologyMap (b8H K L) n c = v at hc
  refine ⟨c, ?_, ?_⟩
  · have he := congrArg (homologyMap (biprod.fst : C ⊞ D ⟶ C) n) hc
    change homologyMap (biprod.fst : C ⊞ D ⟶ C) n
        (homologyMap (b8H K L) n c) =
      homologyMap (biprod.fst : C ⊞ D ⟶ C) n v at he
    rw [← ConcreteCategory.comp_apply, gjT, hfst] at he
    exact he
  · have he := congrArg (homologyMap (biprod.snd : C ⊞ D ⟶ D) n) hc
    change homologyMap (biprod.snd : C ⊞ D ⟶ D) n
        (homologyMap (b8H K L) n c) =
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n v at he
    rw [← ConcreteCategory.comp_apply, gjU, hsnd] at he
    exact he
theorem g40
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (aiG (K ∩ L) (n + 1))) :
    Mono (homologyMap (b8H K L) n) := by
  have hQ : IsZero ((cxO Kᶜ Lᶜ).homology (n + 1)) :=
    IsZero.of_iso hI (g4Z K L hK hL (n + 1))
  exact ((eGz K L).homology_exact₁
    (n + 1) n rfl).mono_g (hQ.eq_zero_of_src _)
theorem fzz
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (aiG (K ∩ L) (n + 1)))
    {a b : aiG (K ∪ L) n}
    (h₁ : ahH (Set.subset_union_left : K ⊆ K ∪ L) n a =
      ahH (Set.subset_union_left : K ⊆ K ∪ L) n b)
    (h₂ : ahH (Set.subset_union_right : L ⊆ K ∪ L) n a =
      ahH (Set.subset_union_right : L ⊆ K ∪ L) n b) : a = b := by
  let := g40 K L hK hL n hI
  apply (ModuleCat.mono_iff_injective (homologyMap (b8H K L) n)).mp
    inferInstance
  apply ggY
  · simpa only [← ConcreteCategory.comp_apply,
      gjT] using h₁
  · simpa only [← ConcreteCategory.comp_apply,
      gjU] using h₂
theorem g4X
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (aiG (K ∩ L) (n + 1)))
    (hK₀ : IsZero (aiG K n))
    (hL₀ : IsZero (aiG L n)) :
    IsZero (aiG (K ∪ L) n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => fzz K L hK hL n hI ?_ ?_⟩
  · exact (ModuleCat.isZero_iff_subsingleton.mp hK₀).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp hL₀).elim _ _
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Set
universe u
namespace Poincare.Topology
attribute [local instance 2000] Submodule.Quotient.module
variable {X : Type u} [Qb X]
theorem iOb (X : Type u) [Qb X] (n : Nat) :
    CategoryTheory.Projective ((zY X).X n) := by
  let : Module.Free Int ((zY X).X n) :=
    Module.Free.of_equiv (aCU X n).symm
  infer_instance
def aeVq (A : Set X) (n : Nat) :
    (ahz A).X n ≃ₗ[Int]
      ({s : C(anC n, X) // ¬range s ⊆ A} →₀ ULift.{u} Int) := by
  classical
  let S : Set C(anC n, X) := {s | ¬range s ⊆ A}
  let F : (zY X).X n →ₗ[Int] (S →₀ ULift.{u} Int) :=
    (Finsupp.lsubtypeDomain S).comp (aCU X n).toLinearMap
  have hF (c : (zY X).X n) (s : S) :
      F c s = aCU X n c s.val := rfl
  have hsurj : Function.Surjective F := by
    intro c
    refine ⟨(aCU X n).symm
      ((Finsupp.supportedEquivFinsupp (R := Int) S).symm c).val, ?_⟩
    apply Finsupp.ext
    intro s
    rw [hF, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f s)
      ((Finsupp.supportedEquivFinsupp (R := Int) S).apply_symm_apply c)
  have hker : LinearMap.ker F =
      LinearMap.range ((ahU A).f n).hom := by
    ext c
    rw [LinearMap.mem_ker, cd0]
    constructor
    · intro hc s hs
      by_contra h
      have he := congrArg (fun f => f ⟨s, h⟩) hc
      exact (Finsupp.mem_support_iff.mp hs) he
    · intro hc
      apply Finsupp.ext
      intro s
      rw [hF]
      by_contra h
      exact s.property (hc s.val (Finsupp.mem_support_iff.mpr h))
  exact (g5l A n).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (F.quotKerEquivOfSurjective hsurj))
theorem g5f (A : Set X) (n : Nat) :
    CategoryTheory.Projective ((ahz A).X n) := by
  let : Module.Free Int ((ahz A).X n) :=
    Module.Free.of_equiv (aeVq A n).symm
  infer_instance
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X]
theorem aeVp [T2Space X]
    (K : Set X) (n : Nat) (c : (zY X).X n)
    (hc : (agk Kᶜ).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      (agk Uᶜ).f n c = 0 := by
  classical
  let F := (aCU X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : Qe S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range ((ahU Kᶜ).f n).hom :=
    (cdW (ahU Kᶜ) n c).mp hc
  have hs := (cd0 Kᶜ n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxS
    obtain ⟨s, hsf, hxs⟩ := Set.mem_iUnion₂.mp hxS
    exact hs s hsf hxs hx
  · rw [compl_compl]
    apply (cdW (ahU S) n c).mpr
    apply (cd0 S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩
theorem skY [T2Space X]
    (K : Set X) (n : Nat) (a : a2o Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ ∃ hKU : K ⊆ U,
      ∃ b : a2o Uᶜ n,
        homologyMap (aAK (Set.compl_subset_compl.mpr hKU)) n b = a := by
  let C := zY X
  let R := ahz Kᶜ
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := cdX (ahU Kᶜ) n
    (R.iCycles n z)
  let m := (ComplexShape.down Nat).next n
  have hdc : (agk Kᶜ).f m (C.d n m c) = 0 := by
    have he := congrArg (fun g => g c) ((agk Kᶜ).comm n m)
    change R.d n m ((agk Kᶜ).f n c) =
      (agk Kᶜ).f m (C.d n m c) at he
    rw [hc] at he
    exact he.symm.trans (congrArg (fun g => g z) (R.iCycles_d n m))
  obtain ⟨U, hU, hKU, hdU⟩ :=
    aeVp K m (C.d n m c) hdc
  let Q := ahz Uᶜ
  let f : Q ⟶ R := aAK (Set.compl_subset_compl.mpr hKU)
  let q : Q.X n := (agk Uᶜ).f n c
  have hq : (Q.sc n).g q = 0 := by
    have he := congrArg (fun g => g c) ((agk Uᶜ).comm n m)
    change Q.d n m q = (agk Uᶜ).f m (C.d n m c) at he
    exact he.trans hdU
  let w : Q.cycles n := (Q.sc n).cyclesMk q hq
  have hw : Q.iCycles n w = q := (Q.sc n).i_cyclesMk q hq
  have hwz : cyclesMap f n w = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles n)).mp inferInstance
    have hi := congrArg (fun g => g w) (cyclesMap_i f n)
    change R.iCycles n (cyclesMap f n w) = f.f n (Q.iCycles n w) at hi
    rw [hi, hw]
    have hp := congrArg (fun g => g.f n c)
      (bnO (Set.compl_subset_compl.mpr hKU))
    change f.f n q = (agk Kᶜ).f n c at hp
    exact hp.trans hc
  refine ⟨U, hU, hKU, Q.homologyπ n w, ?_⟩
  have he := congrArg (fun g => g w) (homologyπ_naturality (φ := f) (i := n))
  change homologyMap f n (Q.homologyπ n w) = R.homologyπ n (cyclesMap f n w) at he
  rw [hwz, hz] at he
  exact he
theorem aeRH [T2Space X]
    (K : Set X) (n : Nat) (a : a2o Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ (L : Set X) (hKL : K ⊆ L), L ⊆ U →
        ∃ b : a2o Lᶜ n,
          homologyMap (aAK
            (Set.compl_subset_compl.mpr hKL)) n b = a := by
  obtain ⟨U, hU, hKU, b, hb⟩ := skY K n a
  refine ⟨U, hU, hKU, ?_⟩
  intro L hKL hLU
  refine ⟨homologyMap (aAK (Set.compl_subset_compl.mpr hLU)) n b, ?_⟩
  have hc : aAK (Set.compl_subset_compl.mpr hLU) ≫
      aAK (Set.compl_subset_compl.mpr hKL) =
        aAK (Set.compl_subset_compl.mpr hKU) := by
    rw [g0K]
  have he := congrArg (fun g : ahz Uᶜ ⟶ ahz Kᶜ =>
    homologyMap g n b) hc
  rw [homologyMap_comp] at he
  exact he.trans hb
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits Metric
open scoped ContinuousMap Topology
universe u
namespace Poincare.Topology
def aeUR :
    ayQ (sphere (0 : Qa Real (Fin 2)) 1) 1 ≅
      akY := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    kAv 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : Qa Real (Fin 2)) 1) ⁻¹' A
  let aeUS := skF A B hA hB hcover
  let smP : AB ≃ₕ sphere (0 : Qa Real (Fin 1)) 1 :=
    ((kEy A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := cjH smP 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let aeUV := gjF iAB
  let aeUW :
      kernel (bjZ AB) ≅
        kernel (bjZ
          (sphere (0 : Qa Real (Fin 1)) 1)) := by
    apply kernel.mapIso (bjZ AB)
      (bjZ
      (sphere (0 : Qa Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change bjZ AB ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (eGv smP.toFun).symm
  exact ⟨aeUS ≪≫ aeUV ≪≫ aeUW ≪≫
    aeUQ⟩
def gEW :
    ayQ (sphere (0 : Qa Real (Fin 3)) 1) 2 ≅
      akY :=
  smN 0 ≪≫ aeUR
def zX7 :
    ayQ (sphere (0 : Qa Real (Fin 4)) 1) 3 ≅
      akY :=
  smN 1 ≪≫ gEW
end Poincare.Topology
end
end
section
open CategoryTheory Limits Metric
open scoped ContinuousMap Topology
namespace Poincare.Topology
noncomputable section
private theorem aeUL (n : Nat) (hn : n ≠ 0) :
    IsZero (ayQ (sphere (0 : Qa Real (Fin 1)) 1) n) := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : sphere (0 : Qa Real (Fin 1)) 1 ≃ sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  have hfinite : (sphere (0 : Real) 1).Finite := by
    rw [Real.sphere_eq_pair 0 (by norm_num)]
    exact Set.toFinite _
  let : Fintype (sphere (0 : Real) 1) := hfinite.fintype
  let : Finite (sphere (0 : Qa Real (Fin 1)) 1) :=
    Finite.of_equiv (sphere (0 : Real) 1) eS.symm
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat Int) n akY
      (TopCat.of (sphere (0 : Qa Real (Fin 1)) 1)) hn
private def smL (m n : Nat) :
    ayQ (sphere (0 : Qa Real (Fin (m + 2))) 1) (n + 2) ≅
      ayQ (sphere (0 : Qa Real (Fin (m + 1))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    kAv m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨slN A B hA hB hcover n ≪≫
    cjH
      (((kEy A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩
theorem smM (n : Nat) :
    IsZero (ayQ
      (sphere (0 : Qa Real (Fin 3)) 1) (n + 3)) :=
  (aeUL (n + 1) (by omega)).of_iso
    (smL 1 (n + 1) ≪≫ smL 0 n)
theorem aeQ4 (n : Nat) :
    IsZero (a2o
      ({0}ᶜ : Set (Qa Real (Fin 3))) (n + 4)) := by
  let E := Qa Real (Fin 3)
  let e : a2o ({0}ᶜ : Set E) (n + 4) ≅
      ayQ (sphere (0 : E) 1) (n + 3) :=
    g1K ({0}ᶜ : Set E) (n + 2) ≪≫
      cjH (e6K E) (n + 3)
  exact (smM n).of_iso e
end
end Poincare.Topology
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.eF5
open Poincare.Analysis.Sobolev.bR5
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def dkf
    {Ω : Set E} (B : apg d Ω)
    (N : ℝ) {Ω' : Set E} (a1c : Qe (closure Ω'))
    (k : Fin d) : ℝ :=
  max
    (((1 / ((B.lam / 8) / (Fintype.card (Fin d) : ℝ)))
          * (Classical.choose
              (apg.gio
                (d := d) B a1c))^2
          * N^2 * (Fintype.card (Fin d) : ℝ)^2)
      + (((Classical.choose
              (apg.dLh
                (d := d) B k a1c))^2
            / (4 * ((B.lam / 8) / (Fintype.card (Fin d) : ℝ))))
          * (Fintype.card (Fin d) : ℝ)^2)
      + (2 * (Classical.choose
              (apg.dLh
                (d := d) B k a1c))
          * N * (Fintype.card (Fin d) : ℝ)^2)
      + max (4 * (B.lam / 8) * N^2)
          ((Classical.choose
              (apg.fAS
                (d := d) B a1c))^2 / (2 * (B.lam / 8)))
      + max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8))))
    (max
      (max (4 * (B.lam / 8) * N^2)
        ((Classical.choose
            (apg.fAS
              (d := d) B a1c))^2 / (2 * (B.lam / 8))))
      (max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8)))))
theorem jhK
    {Ω : Set E} (B : apg d Ω)
    {N : ℝ} (hN : 0 ≤ N) {Ω' : Set E}
    (a1c : Qe (closure Ω')) (k : Fin d) :
    0 ≤ dkf (d := d) B N a1c k := by
  classical
  have hε₀ : (0 : ℝ) < B.lam / 8 := div_pos B.cOD (by norm_num)
  have hd_pos : (0 : ℝ) < (Fintype.card (Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have cxG : 0 < (B.lam / 8) / (Fintype.card (Fin d) : ℝ) := div_pos hε₀ hd_pos
  rw [dkf]
  refine le_max_of_le_left ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr cxG).le
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [cxG])
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    refine mul_nonneg (by linarith) ?_
    exact (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).1
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le
theorem ad6h
    {Ω : Set E} (B : apg d Ω)
    {u f : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    (e7n : ∀ {Ω' : Set E}, Qe (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qj ℝ (⊤ : ℕ∞) η) (aLB : Qf η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (d1K : closure Ω' ⊆ Ω)
    (a1c : Qe (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (Poincare.Analysis.Sobolev.oI k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (eF6 : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
          ∂(volume : Measure E))
    (gip : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        (B.lam / 2) * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
          ∂(volume : Measure E) +
        dkf (d := d) B N a1c k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have i91 : (0 : ℝ) < B.lam / 8 := div_pos B.cOD (by norm_num)
  have hC1 := ad6i (d := d) B a9J aVc
    hη aLB blX cNy a1c
    bxe k cNz (B.lam / 8) i91
  have hC2 := ad6j (d := d) B aVc
    hη aLB blX hΩ' a1c
    bxe k (B.lam / 8) i91
  have hC3 := ad6k (d := d) B a9J aVc
    hη aLB blX hN cNy a1c
    bxe k cNz
  have hCc := ad6l (d := d) B a9J aVc
    hη aLB hΩ' d1K a1c bxe k
    (B.lam / 8) i91 eF6
    cNz
  have ad6m : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x)^2
          ∂(volume : Measure E) := by
    intro h hh aS8
    have kBL := eF6 hh aS8
    have d1L : ∀ x : E,
        (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g k) x)^2 ≤
          (η x)^2 * ∑ i : Fin d,
            (Poincare.Analysis.Sobolev.oI k h (g i) x)^2 := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have ad6n : k ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ k
      have ad6o :
          (Poincare.Analysis.Sobolev.oI k h (g k) x)^2 ≤
            ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x)^2 :=
        Finset.single_le_sum
          (f := fun i => (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
          (fun i _ => sq_nonneg _) ad6n
      exact ad6o
    have ad6p : Integrable (fun x : E =>
        (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g k) x)^2)
        (volume : Measure E) := by
      have hint := fAT (d := d) aVc hη aLB
        k k h 1
      have h_eq : (fun x : E => (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g k) x)^2) =
          (fun x : E => 1 * (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g k) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have ad6q : Integrable (fun x : E =>
        (η x)^2 * ∑ i : Fin d,
          (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
        (volume : Measure E) := by
      have giq : ∀ i : Fin d, Integrable (fun x : E =>
          (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        have hint := fAT (d := d) aVc hη aLB
          i k h 1
        have h_eq : (fun x : E => (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) =
            (fun x : E => 1 * (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
          funext x; ring
        rw [h_eq]
        exact hint
      have elv := integrable_finsetSum (Finset.univ : Finset (Fin d))
        (fun i _ => giq i)
      have h_eq : (fun x : E =>
          (η x)^2 * ∑ i : Fin d,
            (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) =
          (fun x : E => ∑ i : Fin d,
            (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
        funext x
        rw [Finset.mul_sum]
      rw [h_eq]
      exact elv
    have eF7 :
        ∫ x, (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
            ∂(volume : Measure E) ≤
          ∫ x, (η x)^2 * ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x)^2
            ∂(volume : Measure E) :=
      integral_mono ad6p ad6q d1L
    have afGj :
        2 * ∫ x, (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
            ∂(volume : Measure E) ≤
          2 * ∫ x, (η x)^2 * ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x)^2
            ∂(volume : Measure E) :=
      mul_le_mul_of_nonneg_left eF7 (by linarith)
    linarith
  have hCf := ad6r (d := d) e7n a9J
    hη aLB d1K a1c bxe k
    cNz ad6m
    (B.lam / 8) i91
  set cFE : ℝ := B.lam / 8 with ad6s
  set Λ : ℝ := Classical.choose
    (apg.gio (d := d) B a1c)
    with ad6t
  set M : ℝ := Classical.choose
    (apg.dLh (d := d) B k a1c)
    with hM_eq
  set Mc : ℝ := Classical.choose
    (apg.fAS (d := d) B a1c)
    with ad6u
  set an0 : ℝ := (Fintype.card (Fin d) : ℝ) with eF8
  have hd_pos : 0 < an0 := by
    rw [eF8]; exact_mod_cast Fintype.card_pos
  have nAO : 0 < cFE := i91
  have cxG : 0 < cFE / an0 := div_pos nAO hd_pos
  set C1 : ℝ := (1 / (cFE / an0)) * Λ^2 * N^2 * an0^2 with ad6v
  set C2 : ℝ := (M^2 / (4 * (cFE / an0))) * an0^2 with ad6w
  set C3 : ℝ := 2 * M * N * an0^2 with ad6x
  set Cc : ℝ := max (4 * cFE * N^2) (Mc^2 / (2 * cFE)) with ad6y
  set Cf : ℝ := max (4 * cFE * N^2) (1 / (2 * cFE)) with ad6z
  have sas : 0 ≤ Λ :=
    (Classical.choose_spec
      (apg.gio (d := d) B a1c)).1
  have aRD : 0 ≤ M :=
    (Classical.choose_spec
      (apg.dLh
        (d := d) B k a1c)).1
  have sau : 0 ≤ Mc :=
    (Classical.choose_spec
      (apg.fAS (d := d) B a1c)).1
  have ad6A : 0 ≤ C1 := by
    rw [ad6v]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr cxG).le
  have ad6B : 0 ≤ C2 := by
    rw [ad6w]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [cxG])
  have ad6C : 0 ≤ C3 := by
    rw [ad6x]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) aRD
  have ad6D : 0 ≤ Cc := by
    rw [ad6y]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) nAO.le
  have ad6E : 0 ≤ Cf := by
    rw [ad6z]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) nAO.le
  set C : ℝ := max (C1 + C2 + C3 + Cc + Cf) (max Cc Cf) with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ad6A ad6B) ad6C) ad6D) ad6E
  intro h hh aS8
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
    ∂(volume : Measure E) with ad6F
  set G : ℝ := ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
    ∂(volume : Measure E) with ad6G
  set U : ℝ := ∫ x in Ω', (u x)^2 ∂(volume : Measure E) with afGk
  set F : ℝ := ∫ x in Ω', (f x)^2 ∂(volume : Measure E) with ad6H
  have afGl : 0 ≤ I := by
    refine integral_nonneg ?_
    intro x
    refine mul_nonneg (sq_nonneg _) ?_
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ad6I : 0 ≤ G := integral_nonneg
    (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have ad6J : 0 ≤ U := integral_nonneg (fun x => sq_nonneg _)
  have ad6K : 0 ≤ F := integral_nonneg (fun x => sq_nonneg _)
  have ad6L := gip hh aS8
  have ad6M := hC1 hh aS8
  have ad6N := hC2 hh aS8
  have ad6O := hC3 hh aS8
  have afGm := hCc hh aS8
  have afGn := hCf hh aS8
  have ad6P : 4 * cFE = B.lam / 2 := by
    rw [ad6s]; ring
  have d1M : B.lam * I ≤
      4 * cFE * I + (C1 + C2 + C3 + Cc + Cf) * G + Cc * U + Cf * F := by
    have nAP :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
          |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| +
          |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
          |∫ x in Ω, f x *
              Poincare.Analysis.Sobolev.beM.bpM
                k h η u x| +
          |∫ x in Ω, B.c x * u x *
              Poincare.Analysis.Sobolev.beM.bpM
                k h η u x ∂(volume : Measure E)| ≤
        (cFE * I + C1 * G) + (cFE * I + C2 * G) + (C3 * G) +
          (cFE * I + Cf * (G + F)) + (cFE * I + Cc * (G + U)) := by
      have h1 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| ≤ cFE * I + C1 * G := ad6M
      have h1' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| ≤ cFE * I + C1 * G := by
        rw [← abs_neg]; exact h1
      have h2 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| ≤ cFE * I + C2 * G := ad6N
      have h2' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| ≤ cFE * I + C2 * G := by
        rw [← abs_neg]; exact h2
      have h3 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| ≤ C3 * G := ad6O
      have h3' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| ≤ C3 * G := by
        rw [← abs_neg]; exact h3
      linarith
    refine ad6L.trans (nAP.trans ?_)
    have ad6Q : Cc * (G + U) = Cc * G + Cc * U := by ring
    have ad6R : Cf * (G + F) = Cf * G + Cf * F := by ring
    linarith [ad6Q, ad6R]
  rw [show (4 * cFE * I) = (B.lam / 2) * I from by rw [ad6P]] at d1M
  have ad6S : C1 + C2 + C3 + Cc + Cf ≤ C := le_max_left _ _
  have ad6T : Cc ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have ad6U : Cf ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have bpN : (C1 + C2 + C3 + Cc + Cf) * G ≤ C * G :=
    mul_le_mul_of_nonneg_right ad6S ad6I
  have bVs : Cc * U ≤ C * U :=
    mul_le_mul_of_nonneg_right ad6T ad6J
  have i92 : Cf * F ≤ C * F :=
    mul_le_mul_of_nonneg_right ad6U ad6K
  have sav : C * (G + U + F) = C * G + C * U + C * F := by ring
  have ad6V : dkf (d := d) B N a1c k = C :=
    rfl
  rw [ad6V]
  linarith
theorem ad6W
    {Ω : Set E} (B : apg d Ω)
    {u f : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    (e7n : ∀ {Ω' : Set E}, Qe (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qj ℝ (⊤ : ℕ∞) η) (aLB : Qf η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (d1K : closure Ω' ⊆ Ω)
    (a1c : Qe (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (Poincare.Analysis.Sobolev.oI k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (eF6 : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
          ∂(volume : Measure E))
    (gip : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        dkf (d := d) B N a1c k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := ad6h
    (d := d) B a9J e7n aVc hη aLB blX hN
    cNy hΩ' d1K a1c bxe k
    cNz eF6
    gip
  intro h hh aS8
  have h_main := hC hh aS8
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
    ∂(volume : Measure E) with ad6F
  have afGo : B.lam * I - (B.lam / 2) * I = (B.lam / 2) * I := by ring
  linarith [h_main]
theorem sax
    {Ω : Set E} (B : apg d Ω)
    {u f : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    (e7n : ∀ {Ω' : Set E}, Qe (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qj ℝ (⊤ : ℕ∞) η) (aLB : Qf η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (d1K : closure Ω' ⊆ Ω)
    (a1c : Qe (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (nAQ : ∀ x ∈ Ω'', η x = 1)
    (dwl : MeasurableSet Ω'')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (Poincare.Analysis.Sobolev.oI k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (eF6 : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
          ∂(volume : Measure E))
    (gip : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        dkf (d := d) B N a1c k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := ad6W
    (d := d) B a9J e7n aVc hη aLB blX hN
    cNy hΩ' d1K a1c bxe k
    cNz eF6
    gip
  intro h hh aS8
  have h_main := hC hh aS8
  set sumSq : E → ℝ := fun x : E => ∑ i : Fin d,
    Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
    with ad6X
  have saz : ∀ x : E, 0 ≤ sumSq x := by
    intro x; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have d1L : ∀ x : E,
      Ω''.indicator sumSq x ≤ (η x)^2 * sumSq x := by
    intro x
    by_cases hx : x ∈ Ω''
    · rw [Set.indicator_of_mem hx]
      rw [nAQ x hx, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (sq_nonneg _) (saz x)
  have saA : Integrable (fun x : E => (η x)^2 * sumSq x)
      (volume : Measure E) := by
    have giq : ∀ i : Fin d, Integrable (fun x : E =>
        (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
        (volume : Measure E) := by
      intro i
      have hint := fAT (d := d) aVc hη aLB
        i k h 1
      have h_eq : (fun x : E => (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) =
          (fun x : E => 1 * (η x)^2 *
          (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have elv := integrable_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => giq i)
    have h_eq : (fun x : E => (η x)^2 * sumSq x) =
        (fun x : E => ∑ i : Fin d,
          (η x)^2 * (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
      funext x
      simp only [ad6X, Finset.mul_sum]
    rw [h_eq]
    exact elv
  have kBM : Integrable (fun x : E => Ω''.indicator sumSq x)
      (volume : Measure E) := by
    refine saA.mono' ?_ ?_
    · refine AEStronglyMeasurable.indicator ?_ dwl
      have ad6Y : ∀ i : Fin d, AEStronglyMeasurable
          (fun x : E => (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        exact (elw (d := d) k h
          (aVc i).aestronglyMeasurable).pow 2
      have ad6Z : AEStronglyMeasurable
          (fun x : E => ∑ i : Fin d,
            (Poincare.Analysis.Sobolev.oI k h (g i) x)^2)
          (volume : Measure E) := by
        have kBN := Finset.aestronglyMeasurable_sum
          (Finset.univ : Finset (Fin d)) (fun i _ => ad6Y i)
        have h_eq : (∑ i ∈ (Finset.univ : Finset (Fin d)),
              fun x : E => (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) =
            (fun x : E => ∑ i : Fin d,
              (Poincare.Analysis.Sobolev.oI k h (g i) x)^2) := by
          funext x
          rw [Finset.sum_apply]
        rw [h_eq] at kBN
        exact kBN
      exact ad6Z
    · refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      have ad60 : 0 ≤ Ω''.indicator sumSq x :=
        Set.indicator_nonneg (fun y _ => saz y) x
      rw [abs_of_nonneg ad60]
      exact d1L x
  have eF7 : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) ≤
      ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    integral_mono kBM saA d1L
  have i93 : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) =
      ∫ x in Ω'', sumSq x ∂(volume : Measure E) :=
    MeasureTheory.integral_indicator dwl
  rw [i93] at eF7
  have ad61 : 0 ≤ B.lam / 2 := by linarith [B.cOD]
  have bpN : (B.lam / 2) * ∫ x in Ω'', sumSq x ∂(volume : Measure E) ≤
      (B.lam / 2) * ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    mul_le_mul_of_nonneg_left eF7 ad61
  exact bpN.trans h_main
theorem saB
    {Ω : Set E} (B : apg d Ω)
    {u f : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    (e7n : ∀ {Ω' : Set E}, Qe (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qj ℝ (⊤ : ℕ∞) η) (aLB : Qf η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (d1K : closure Ω' ⊆ Ω)
    (a1c : Qe (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (nAQ : ∀ x ∈ Ω'', η x = 1)
    (dwl : MeasurableSet Ω'')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (Poincare.Analysis.Sobolev.oI k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (eF6 : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (Poincare.Analysis.Sobolev.beM.bpM
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (Poincare.Analysis.Sobolev.oI k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (Poincare.Analysis.Sobolev.oI k h (g k) x)^2
          ∂(volume : Measure E))
    (gip : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              Poincare.Analysis.Sobolev.oI k h (g i) x *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * Poincare.Analysis.Sobolev.oI k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              Poincare.Analysis.Sobolev.oI k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            Poincare.Analysis.Sobolev.beM.bpM
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨dkf (d := d) B N a1c k,
    jhK (d := d) B hN a1c k, ?_⟩
  intro h hh aS8
  exact sax
    (d := d) B a9J e7n aVc hη aLB blX hN
    cNy hΩ' d1K a1c bxe
    nAQ dwl k
    cNz eF6 gip hh aS8
end Poincare.Analysis.Sobolev.bR5
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem aeoc {χ : E → ℝ}
    (hχ : Qj ℝ (⊤ : ℕ∞) χ) (hc : Qf χ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ A := by
  classical
  have hbounds : ∀ j : ℕ, ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ A := by
    intro j
    exact (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose A hA using hbounds
  refine ⟨∑ j ∈ Finset.range (k + 1), max 0 (A j),
    Finset.sum_nonneg (fun j hj => le_max_left _ _), ?_⟩
  intro j hj x
  exact ((hA j x).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun i hi => le_max_left _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
theorem aeod {x₀ : E} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ χ : E → ℝ, ∃ A : ℝ,
      Qj ℝ (⊤ : ℕ∞) χ ∧ Qf χ ∧
      tsupport χ ⊆ Metric.ball x₀ R ∧
      EqOn χ (fun _ => 1) (Metric.ball x₀ (R / 2)) ∧ 0 ≤ A ∧
      ∀ {u : E → ℝ}, Qj ℝ (⊤ : ℕ∞) u →
        avl 2 (Metric.ball x₀ R) k (fun x => χ x * u x) ≤
          ENNReal.ofReal A * avl 2 (Metric.ball x₀ R) k u := by
  let χ : ContDiffBump x₀ :=
    ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  obtain ⟨A, hA, hbound⟩ :=
    aeoc χ.contDiff χ.hasCompactSupport k
  refine ⟨χ, jbh k A, χ.contDiff, χ.hasCompactSupport, ?_, ?_,
    sdJ k hA, ?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [χ]; linarith)
  · intro x hx
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro u hu
    exact sdK isOpen_ball (by norm_num) k χ.contDiff hu hA
      (fun j hj x hx => hbound j hj x)
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ContDiff
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem aenz {V : Set E} (hV : IsOpen V)
    {c η u : E → ℝ} (hc : Qj ℝ ∞ c) (hη : Qj ℝ ∞ η)
    (hηc : Qf η) (hηV : tsupport η ⊆ V)
    (hu : Qj ℝ ∞ u) (i : Fin d) :
    (∫ x in V, c x * aeK i u x * ((η x * η x) * u x)) =
      -(1 / 2 : ℝ) * ∫ x in V, u x ^ 2 *
        aeK i (fun y => c y * (η y * η y)) x := by
  let ψ : E → ℝ := fun x => c x * (η x * η x)
  have hψ : Qj ℝ ∞ ψ := hc.mul (hη.mul hη)
  have hψc : Qf ψ := hηc.mul_right.mul_left
  have hψV : tsupport ψ ⊆ V :=
    (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans hηV
  have aaj := aaK.of_contDiff (i := i) hV
    ((hu.mul hu).of_le (by simp)) ψ hψ hψc hψV
  have hprod (x : E) : aeK i (fun y => u y * u y) x =
      2 * u x * aeK i u x := by
    change (fderiv ℝ (fun y => u y * u y) x) (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_mul (hu.differentiable (by simp) x)
      (hu.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, aeK]
    ring
  change (∫ x in V, (u x * u x) * aeK i ψ x) =
    -(∫ x in V, aeK i (fun y => u y * u y) x * ψ x) at aaj
  simp_rw [hprod] at aaj
  have hid : (∫ x in V, 2 * u x * aeK i u x * ψ x) =
      2 * ∫ x in V, c x * aeK i u x * ((η x * η x) * u x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [ψ]
    ring
  rw [hid] at aaj
  have hleft : (∫ x in V, (u x * u x) * aeK i ψ x) =
      ∫ x in V, u x ^ 2 * aeK i (fun y => c y * (η y * η y)) x := by
    simp only [pow_two, ψ]
  rw [hleft] at aaj
  linarith
theorem aenA
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hW : IsOpen W) (hWV : W ⊆ V)
    (c : Fin d → E → ℝ) (hc : ∀ i, Qj ℝ ∞ (c i))
    {η : E → ℝ} (hη : Qj ℝ ∞ η) (hηc : Qf η)
    (hηV : tsupport η ⊆ V) (a1o : range η ⊆ Icc (0 : ℝ) 1)
    (bbM : ∀ x ∈ W, η x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qj ℝ ∞ u →
      MemLp u 2 (volume.restrict V) → MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) =
          ∫ x in V, (f x + ∑ i, c i x * aeK i u x) * φ x) →
      (∫ x in W, ∑ i : Fin d, (aeK i u x) ^ 2) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  let z : E → ℝ := fun x => B.aT5 η η x -
    (1 / 2 : ℝ) * ∑ i, aeK i (fun y => c i y * (η y * η y)) x
  have hz : Ja z :=
    (B.fAU (hη.of_le (by simp)) (hη.of_le (by simp))).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (aF7 ((hc i).mul (hη.mul hη)) i).continuous))
  have mxK : Qf (fun x =>
      ∑ i, aeK i (fun y => c i y * (η y * η y)) x) := by
    apply HasCompactSupport.of_support_subset_isCompact hηc
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro i hi
    have hnot : x ∉ tsupport (fun y => c i y * (η y * η y)) :=
      fun hm => hn ((tsupport_mul_subset_right.trans tsupport_mul_subset_left) hm)
    simp [aeK, fderiv_of_notMem_tsupport ℝ hnot]
  have hzc : Qf z :=
    (fBd B η hηc).sub mxK.mul_left
  obtain ⟨Q, hQ, bsX⟩ :=
    Poincare.Analysis.Sobolev.bR5.di5
      hz hzc
  refine ⟨(1 + Q) / B.lam, div_nonneg (by positivity) B.kBO, ?_⟩
  intro u f hu hum hfm heq
  let v : E → ℝ := fun x => η x * u x
  let φ : E → ℝ := fun x => (η x * η x) * u x
  have hφ : Qj ℝ ∞ φ := (hη.mul hη).mul hu
  have hφc : Qf φ := hηc.mul_right.mul_right
  have hφV : tsupport φ ⊆ V :=
    (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hηV
  have af3 : Integrable (B.aT5 u φ) volume :=
    (B.fAU (hu.of_le (by simp))
      (hφ.of_le (by simp))).integrable_of_hasCompactSupport
        (fBd B u hφc)
  have j8 : Integrable (fun x => u x ^ 2 * B.aT5 η η x) volume :=
    ((hu.continuous.pow 2).mul
      (B.fAU (hη.of_le (by simp))
        (hη.of_le (by simp)))).integrable_of_hasCompactSupport
          (fBd B η hηc).mul_left
  have hfφ : Integrable (fun x => f x * φ x) (volume.restrict V) :=
    hfm.integrable_mul ((hφ.continuous.memLp_of_hasCompactSupport
      (p := 2) hφc).restrict V)
  have hdi (i : Fin d) : Integrable (fun x => c i x * aeK i u x * φ x)
      (volume.restrict V) :=
    (((hc i).continuous.mul (aF7 hu i).continuous).mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left |>.restrict
  have hzi (i : Fin d) : Integrable (fun x => u x ^ 2 *
      aeK i (fun y => c i y * (η y * η y)) x) (volume.restrict V) :=
    ((hu.continuous.pow 2).mul
      (aF7 ((hc i).mul (hη.mul hη)) i).continuous).integrable_of_hasCompactSupport
        (eIl (hηc.mul_right.mul_left) i).mul_left |>.restrict
  have huz : Integrable (fun x => u x ^ 2 * z x) (volume.restrict V) :=
    ((hu.continuous.pow 2).mul hz).integrable_of_hasCompactSupport hzc.mul_left |>.restrict
  have hid : (∫ x in V, B.aT5 v v x) =
      (∫ x in V, f x * φ x) + ∫ x in V, u x ^ 2 * z x := by
    have jbg := heq φ hφ hφc hφV
    simp_rw [add_mul, Finset.sum_mul] at jbg
    rw [integral_add hfφ (integrable_finsetSum _ (fun i _ => hdi i)),
      integral_finsetSum _ (fun i _ => hdi i)] at jbg
    dsimp only [φ] at jbg
    simp_rw [aenz hV (hc _) hη hηc hηV hu] at jbg
    have hident : (∫ x in V, B.aT5 v v x) =
        (∫ x in V, B.aT5 u φ x) +
          ∫ x in V, u x ^ 2 * B.aT5 η η x := by
      simp_rw [show ∀ x, B.aT5 v v x =
          B.aT5 u φ x + u x ^ 2 * B.aT5 η η x from
        sdD B hη hu]
      exact integral_add af3.restrict j8.restrict
    rw [hident, jbg]
    have hzint : (∫ x in V, u x ^ 2 * z x) =
        (∫ x in V, u x ^ 2 * B.aT5 η η x) -
          (1 / 2 : ℝ) * ∑ i, ∫ x in V, u x ^ 2 *
            aeK i (fun y => c i y * (η y * η y)) x := by
      simp only [z, mul_sub, mul_left_comm (u _ ^ 2) (1 / 2 : ℝ), Finset.mul_sum]
      rw [integral_sub j8.restrict
        (integrable_finsetSum _ (fun i _ => (hzi i).const_mul (1 / 2 : ℝ))),
        integral_finsetSum _ (fun i _ => (hzi i).const_mul (1 / 2 : ℝ))]
      simp_rw [integral_const_mul]
    rw [hzint, ← Finset.mul_sum]
    ring
  have j4 : (∫ x in V, B.aT5 v v x) ≤
      (1 + Q) * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
    rw [hid, ← integral_add hfφ huz,
      ← integral_add hum.integrable_sq hfm.integrable_sq, ← integral_const_mul]
    apply integral_mono (hfφ.add huz)
      ((hum.integrable_sq.add hfm.integrable_sq).const_mul (1 + Q))
    intro x
    have hηx := a1o (mem_range_self x)
    have boi : (η x) ^ 2 ≤ 1 := by nlinarith [hηx.1, hηx.2]
    have habs : |f x * φ x| ≤ |f x * u x| := by
      dsimp only [φ]
      rw [show f x * (η x * η x * u x) = (η x)^2 * (f x * u x) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) boi
    have hfu : |f x * u x| ≤ (f x)^2 + (u x)^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f x| - |u x|), sq_abs (f x), sq_abs (u x)]
    have bXe : u x ^ 2 * z x ≤ u x ^ 2 * Q :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bsX x)) (sq_nonneg _)
    have hsource := (le_abs_self (f x * φ x)).trans (habs.trans hfu)
    dsimp only [Pi.add_apply]
    nlinarith [mul_nonneg hQ (sq_nonneg (f x))]
  have nW := aens
    B hV hVΩ hW hWV hη hηc bbM hu
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ B.cOD).mpr
  simpa only [mul_comm B.lam, aeK] using nW.trans j4
theorem aenB
    {Ω V W : Set E} (B : apg d Ω)
    (hV : IsOpen V) (hVΩ : V ⊆ Ω) (hW : IsOpen W)
    (hWc : Qe (closure W)) (hWV : closure W ⊆ V)
    (c : Fin d → E → ℝ) (hc : ∀ i, Qj ℝ ∞ (c i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : E → ℝ}, Qj ℝ ∞ u →
      MemLp u 2 (volume.restrict V) → MemLp f 2 (volume.restrict V) →
      (∀ φ : E → ℝ, Qj ℝ ∞ φ → Qf φ → tsupport φ ⊆ V →
        (∫ x in V, B.aT5 u φ x) =
          ∫ x in V, (f x + ∑ i, c i x * aeK i u x) * φ x) →
      (∫ x in W, ∑ i : Fin d, (aeK i u x) ^ 2) ≤
        C * ((∫ x in V, u x ^ 2) + ∫ x in V, f x ^ 2) := by
  obtain ⟨η, hη, hηc, a1o, bbM, hηV⟩ :=
    apg.bzR hWc hV hWV
  exact aenA B hV hVΩ hW
    (subset_closure.trans hWV) c hc hη hηc hηV a1o
    (fun x hx => bbM x (subset_closure hx))
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter Topology
open scoped ContDiff
open Poincare.Analysis.Sobolev.aOi
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem kLc
    {O V : Set E} (hO : IsOpen O) (hVc : Qe (closure V))
    (hVO : closure V ⊆ O) {u : E → ℝ} (hu : Qq ℝ ∞ u O) :
    ∃ v : E → ℝ, Qj ℝ ∞ v ∧ EqOn v u V := by
  obtain ⟨χ, hχ, _, _, awy, e9v⟩ :=
    apg.bzR hVc hO hVO
  refine ⟨fun x => χ x * u x, g3c hO hχ hu e9v, ?_⟩
  intro x hx
  simp only [awy x (subset_closure hx), one_mul]
theorem aenn [NeZero d]
    {O V : Set E} (hO : IsOpen O) (hVc : Qe (closure V))
    (hVO : closure V ⊆ O) (a : E → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → E → ℝ)
    (ha : ∀ i j, Qq ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    (hb : ∀ i, Qq ℝ ∞ (b i) O) :
    ∃ (B : apg d univ) (b' : Fin d → E → ℝ),
      (∀ i, Qj ℝ ∞ (b' i)) ∧ EqOn B.a a V ∧ (∀ i, EqOn (b' i) (b i) V) := by
  obtain ⟨U, _, hVU, _, _, B, hBa, _⟩ :=
    gm9 hO hVc hVO a (fun _ => 0)
      ha hpos contDiffOn_const
  choose b' hb' heq using fun i => kLc hO hVc hVO (hb i)
  exact ⟨B, b', hb', hBa.mono (subset_closure.trans hVU), heq⟩
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Elliptic.Iteration
namespace Poincare.Analysis.Elliptic.aXR
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem nEF {Ω : Set E} {p : ℝ≥0∞} {r s : ℕ}
    (hrs : r ≤ s) (u : E → ℝ) :
    avl p Ω r u ≤ avl p Ω s u := by
  unfold avl
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right hrs 1))
    (fun i hi hn => zero_le)
theorem jbi {V W : Set E} (hWV : W ⊆ V)
    (p : ℝ≥0∞) (r : ℕ) (u : E → ℝ) :
    avl p W r u ≤ avl p V r u := by
  unfold avl
  exact Finset.sum_le_sum fun j hj =>
    eLpNorm_mono_measure _ (Measure.restrict_mono hWV le_rfl)
theorem kCJ [NeZero d] {Ω : Set E} (_hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℕ) {u v : E → ℝ}
    (hu : Qj ℝ (⊤ : ℕ∞) u) (hv : Qj ℝ (⊤ : ℕ∞) v) :
    avl p Ω r (fun x => u x + v x) ≤
      avl p Ω r u + avl p Ω r v := by
  classical
  unfold avl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have huj : Qj ℝ j u := hu.of_le (by exact_mod_cast le_top)
  have hvj : Qj ℝ j v := hv.of_le (by exact_mod_cast le_top)
  have hsum : (fun x => ‖iteratedFDeriv ℝ j (fun y => u y + v y) x‖) =
      (fun x => ‖iteratedFDeriv ℝ j u x + iteratedFDeriv ℝ j v x‖) := by
    funext x
    exact congrArg norm (fun_iteratedFDeriv_add_apply huj.contDiffAt hvj.contDiffAt)
  rw [hsum, eLpNorm_norm, eLpNorm_norm, eLpNorm_norm]
  exact eLpNorm_add_le
    (hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
    (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable hp
theorem nEG [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℕ) {ι : Type*} (s : Finset ι)
    {u : ι → E → ℝ} (hu : ∀ i ∈ s, Qj ℝ (⊤ : ℕ∞) (u i)) :
    avl p Ω r (fun x => ∑ i ∈ s, u i x) ≤
      ∑ i ∈ s, avl p Ω r (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avl]
  | @insert i s hi ih =>
      have hsum := kCJ hΩ hp r
        (hu i (Finset.mem_insert_self i s))
        (by
          simpa only [Finset.sum_insert hi] using
            ContDiff.sum (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
      simpa only [Finset.sum_insert hi] using hsum.trans (add_le_add le_rfl
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))))
theorem g3Y [NeZero d] {Ω : Set E}
    {p : ℝ≥0∞} (r : ℕ) (i : Fin d) {u : E → ℝ}
    (hu : Qj ℝ (⊤ : ℕ∞) u) :
    avl p Ω r (Iteration.aeK i u) ≤
      avl p Ω (r + 1) u := by
  classical
  unfold avl
  calc
    ∑ j ∈ Finset.range (r + 1),
        eLpNorm (fun x => ‖iteratedFDeriv ℝ j (Iteration.aeK i u) x‖) p
          (volume.restrict Ω) ≤
        ∑ j ∈ Finset.range (r + 1),
          eLpNorm (fun x => ‖iteratedFDeriv ℝ (j + 1) u x‖) p
            (volume.restrict Ω) := by
      apply Finset.sum_le_sum
      intro j hj
      apply eLpNorm_mono_ae
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_norm, norm_norm]
        change ‖iteratedFDeriv ℝ j (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) x‖ ≤ _
        exact nEu hu i j x
    _ ≤ ∑ j ∈ Finset.range (r + 1 + 1),
        eLpNorm (fun x => ‖iteratedFDeriv ℝ j u x‖) p (volume.restrict Ω) := by
      rw [Finset.sum_range_succ' (n := r + 1)]
      exact le_self_add
theorem aen0 {u : E → ℝ}
    (hu : Qj ℝ (⊤ : ℕ∞) u) (r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (r + 1) u x‖ ≤
      ∑ i : Fin d, ‖iteratedFDeriv ℝ r (Iteration.aeK i u) x‖ := by
  classical
  have hfd : Qj ℝ (⊤ : ℕ∞) (fderiv ℝ u) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg (fun i hi => norm_nonneg _))
  intro v
  apply ContinuousLinearMap.opNorm_le_bound (iteratedFDeriv ℝ r (fderiv ℝ u) x v)
    (mul_nonneg (Finset.sum_nonneg (fun i hi => norm_nonneg _))
      (Finset.prod_nonneg (fun i hi => norm_nonneg _)))
  intro w
  have h_expand : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
    rw [show (fun i : Fin d => w i • EuclideanSpace.single i (1 : ℝ)) =
      (fun i : Fin d => (EuclideanSpace.basisFun (Fin d) ℝ).repr w i •
        (EuclideanSpace.basisFun (Fin d) ℝ) i) from ?_, h]
    funext i
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have bdo (i : Fin d) :
      iteratedFDeriv ℝ r (fderiv ℝ u) x v (EuclideanSpace.single i 1) =
        iteratedFDeriv ℝ r (Iteration.aeK i u) x v := by
    exact (iteratedFDeriv_clm_apply_const_apply hfd
      (by exact_mod_cast le_top)).symm
  calc
    ‖(iteratedFDeriv ℝ r (fderiv ℝ u) x v) w‖ =
        ‖∑ i : Fin d, w i • iteratedFDeriv ℝ r (Iteration.aeK i u) x v‖ := by
      conv_lhs => rw [h_expand]
      rw [map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, bdo]
    _ ≤ ∑ i : Fin d, ‖w i • iteratedFDeriv ℝ r (Iteration.aeK i u) x v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖w‖ *
        (‖iteratedFDeriv ℝ r (Iteration.aeK i u) x‖ * ∏ a, ‖v a‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le w i)
        ((iteratedFDeriv ℝ r (Iteration.aeK i u) x).le_opNorm v)
        (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖iteratedFDeriv ℝ r (Iteration.aeK i u) x‖) *
        (∏ a, ‖v a‖) * ‖w‖ := by
      simp_rw [mul_assoc]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
theorem kCM [NeZero d] {Ω : Set E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℕ) {u : E → ℝ}
    (hu : Qj ℝ (⊤ : ℕ∞) u) :
    avl p Ω (r + 1) u ≤ avl p Ω 0 u +
      ∑ i : Fin d, avl p Ω r (Iteration.aeK i u) := by
  classical
  have hbound (j : ℕ) :
      eLpNorm (fun x => ‖iteratedFDeriv ℝ (j + 1) u x‖) p (volume.restrict Ω) ≤
        ∑ i : Fin d, eLpNorm (fun x => ‖iteratedFDeriv ℝ j (Iteration.aeK i u) x‖)
          p (volume.restrict Ω) := by
    have hnorm : eLpNorm (fun x => ‖iteratedFDeriv ℝ (j + 1) u x‖)
        p (volume.restrict Ω) ≤
        eLpNorm (fun x => ∑ i : Fin d,
          ‖iteratedFDeriv ℝ j (Iteration.aeK i u) x‖) p (volume.restrict Ω) := by
      apply eLpNorm_mono_ae
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_norm, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg (fun i hi => norm_nonneg _))]
        exact aen0 hu j x
    apply hnorm.trans
    have heq : (fun x => ∑ i : Fin d, ‖iteratedFDeriv ℝ j (Iteration.aeK i u) x‖) =
        ∑ i : Fin d, (fun x => ‖iteratedFDeriv ℝ j (Iteration.aeK i u) x‖) := by
      funext x
      rw [Finset.sum_apply]
    rw [heq]
    apply eLpNorm_sum_le _ hp
    intro i hi
    exact ((aF7 hu i).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).norm.aestronglyMeasurable
  unfold avl
  rw [Finset.sum_range_succ' (n := r + 1)]
  norm_num only [Finset.sum_range_one]
  apply (add_le_add (Finset.sum_le_sum (fun j hj => hbound j)) le_rfl).trans_eq
  rw [Finset.sum_comm, add_comm]
end Poincare.Analysis.Elliptic.aXR
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem ad6e {v : E → ℝ} {C : ℝ≥0}
    (hv : Qy C v) (hvc : Qf v) (p : ℝ≥0∞) (w : E) :
    MemLp (fun x => lineDeriv ℝ v x w) p volume := by
  let K := tsupport v
  let q := fun x => lineDeriv ℝ v x w
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hvc.measure_lt_top (μ := volume)⟩
  have hq : MemLp q p (volume.restrict K) :=
    (hv.memLp_lineDeriv (μ := volume.restrict K) w).mono_exponent le_top
  have heq : K.indicator q = q := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have acP : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hz := acP.lineDeriv_eq (𝕜 := ℝ) (v := w)
      simpa only [q, lineDeriv, Pi.zero_apply, deriv_const] using hz.symm
  have hi : MemLp (K.indicator q) p volume :=
    (memLp_indicator_iff_restrict hvc.measurableSet).mpr hq
  rwa [heq] at hi
end Poincare.Analysis.Sobolev.Weak
namespace Poincare.Analysis.Elliptic
open Poincare.Analysis.Sobolev.Weak
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem sap
    {O : Set E} (hO : IsOpen O) {F : Fin d → E → ℝ} {f v : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (hle : ∀ φ : E → ℝ, Qj ℝ (⊤ : ℕ∞) φ → Qf φ →
      tsupport φ ⊆ O → (∀ x, 0 ≤ φ x) →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) ≤
        ∫ x in O, f x * φ x)
    {C : ℝ≥0} (hv : Qy C v) (hv0 : ∀ x, 0 ≤ v x)
    (hvc : Qf v) (hvO : tsupport v ⊆ O) :
    (∫ x in O, ∑ i, F i x * fderiv ℝ v x (EuclideanSpace.single i 1)) ≤
      ∫ x in O, f x * v x := by
  have h := ad59 hO hF hf hle
    (hv.continuous.memLp_of_hasCompactSupport hvc)
    (fun i => ad6e hv hvc 2 (EuclideanSpace.single i 1))
    (fun i => gup hv i) hv0 hvc hvO
  convert h using 1
  apply integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_of_ae hv.ae_differentiableAt] with x hx
  simp only [hx.lineDeriv_eq_fderiv]
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
section nF3
variable {G : Type*} [Ql G] [Qu ℝ G] [Qx G]
omit [Qx G] in
private theorem aeyz
    {A : ℝ → (G →L[ℝ] G)} {a b α β c M : ℝ}
    (_hαβ : α ≤ β) (fcg : a < α) (g39 : β < b)
    (hc_mem : c ∈ Icc α β) (aRD : 0 ≤ M)
    (aEJ : ∀ s ∈ Icc α β, ‖A s‖ ≤ M)
    {Z : ℝ → G} (cXM : ∀ t ∈ Ioo a b, Qm Z (A t (Z t)) t)
    (t : ℝ) (ht : t ∈ Icc α β) :
    ‖Z t‖ ≤ ‖Z c‖ * Real.exp (M * (β - α)) := by
  have hsub : Icc α β ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le fcg hs.1, lt_of_le_of_lt hs.2 g39⟩
  have g4a : Qi Z (Icc α β) := fun s hs =>
    ((cXM s (hsub hs)).continuousAt).continuousWithinAt
  have aeyA : ∀ s ∈ Icc α β, Qh Z (A s (Z s)) (Ici s) s :=
    fun s hs => ((cXM s (hsub hs)).hasDerivWithinAt)
  have aeyB : ∀ s ∈ Icc α β, ‖A s (Z s)‖ ≤ M * ‖Z s‖ + 0 := by
    intro s hs
    have h1 : ‖A s (Z s)‖ ≤ ‖A s‖ * ‖Z s‖ := (A s).le_opNorm (Z s)
    have h2 : ‖A s‖ * ‖Z s‖ ≤ M * ‖Z s‖ :=
      mul_le_mul_of_nonneg_right (aEJ s hs) (norm_nonneg _)
    linarith
  rcases le_total c t with hct | htc
  · have hsub' : Icc c t ⊆ Icc α β := fun s hs =>
      ⟨le_trans hc_mem.1 hs.1, le_trans hs.2 ht.2⟩
    have aeyC : Qi Z (Icc c t) := g4a.mono hsub'
    have aeyD :
        ∀ s ∈ Ico c t, Qh Z (A s (Z s)) (Ici s) s :=
      fun s hs => aeyA s (hsub' (Ico_subset_Icc_self hs))
    have aeyE : ∀ s ∈ Ico c t, ‖A s (Z s)‖ ≤ M * ‖Z s‖ + 0 :=
      fun s hs => aeyB s (hsub' (Ico_subset_Icc_self hs))
    have habs := norm_le_gronwallBound_of_norm_deriv_right_le aeyC
      aeyD (le_refl _) aeyE t (right_mem_Icc.mpr hct)
    rw [gronwallBound_ε0] at habs
    have h_mono : M * (t - c) ≤ M * (β - α) := by
      apply mul_le_mul_of_nonneg_left _ aRD
      linarith [ht.2, hc_mem.1]
    have nF4 : Real.exp (M * (t - c)) ≤ Real.exp (M * (β - α)) :=
      Real.exp_le_exp.mpr h_mono
    calc ‖Z t‖ ≤ ‖Z c‖ * Real.exp (M * (t - c)) := habs
      _ ≤ ‖Z c‖ * Real.exp (M * (β - α)) :=
          mul_le_mul_of_nonneg_left nF4 (norm_nonneg _)
  · set W : ℝ → G := fun s => Z (2 * c - s) with aeyF
    have afIY : t ≤ c := htc
    have aeyG : c ≤ 2 * c - t := by linarith
    have nF5 : ∀ s ∈ Icc c (2 * c - t), 2 * c - s ∈ Icc α β := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have h_eq : 2 * c - (2 * c - t) = t := by ring
        linarith [ht.1, hs.2]
      · have h_eq : 2 * c - c = c := by ring
        linarith [hc_mem.2, hs.1]
    have kDl : Qi W (Icc c (2 * c - t)) := by
      apply ContinuousOn.comp g4a (s := Icc c (2 * c - t))
        (t := Icc α β) (f := fun s => 2 * c - s)
      · exact (continuous_const.sub continuous_id).continuousOn
      · exact nF5
    have gjb : ∀ s ∈ Icc c (2 * c - t),
        Qm W (-(A (2 * c - s) (Z (2 * c - s)))) s := by
      intro s hs
      have hs_mem : (2 * c - s) ∈ Ioo a b := hsub (nF5 s hs)
      have hd : Qm Z (A (2 * c - s) (Z (2 * c - s))) (2 * c - s) :=
        cXM (2 * c - s) hs_mem
      have h_chain : Qm (fun s => 2 * c - s) (-1 : ℝ) s := by
        have h := (hasDerivAt_const s (2 * c)).sub (hasDerivAt_id s)
        have hfun : (fun _ : ℝ => 2 * c) - id = fun r => 2 * c - r := by
          funext r
          rfl
        rw [hfun, zero_sub] at h
        exact h
      have hd' : Qm (Z ∘ (fun s => 2 * c - s))
          ((-1 : ℝ) • A (2 * c - s) (Z (2 * c - s))) s := hd.scomp s h_chain
      have nF6 : (Z ∘ (fun s => 2 * c - s)) = W := rfl
      rw [nF6] at hd'
      have jaN : ((-1 : ℝ) • A (2 * c - s) (Z (2 * c - s)) : G) =
          -(A (2 * c - s) (Z (2 * c - s))) := by
        rw [neg_one_smul]
      rw [jaN] at hd'
      exact hd'
    have aeyH :
        ∀ s ∈ Icc c (2 * c - t),
          Qh W (-(A (2 * c - s) (Z (2 * c - s)))) (Ici s) s :=
      fun s hs => (gjb s hs).hasDerivWithinAt
    have kDm : ∀ s ∈ Ico c (2 * c - t),
        ‖-(A (2 * c - s) (Z (2 * c - s)))‖ ≤ M * ‖W s‖ + 0 := by
      intro s hs
      have h_in : 2 * c - s ∈ Icc α β := nF5 s (Ico_subset_Icc_self hs)
      have h1 : ‖A (2 * c - s) (Z (2 * c - s))‖ ≤ ‖A (2 * c - s)‖ * ‖Z (2 * c - s)‖ :=
        (A _).le_opNorm _
      have h2 : ‖A (2 * c - s)‖ * ‖Z (2 * c - s)‖ ≤ M * ‖Z (2 * c - s)‖ :=
        mul_le_mul_of_nonneg_right (aEJ _ h_in) (norm_nonneg _)
      have aeyI : W s = Z (2 * c - s) := rfl
      rw [aeyI, norm_neg]
      linarith
    have nF7 : ‖W c‖ ≤ ‖Z c‖ := by
      have h_eq : W c = Z c := by
        change Z (2 * c - c) = Z c
        have : 2 * c - c = c := by ring
        rw [this]
      rw [h_eq]
    have habs := norm_le_gronwallBound_of_norm_deriv_right_le kDl
      (fun s hs => aeyH s (Ico_subset_Icc_self hs)) nF7
      kDm (2 * c - t) (right_mem_Icc.mpr aeyG)
    rw [gronwallBound_ε0] at habs
    have aeyJ : W (2 * c - t) = Z t := by
      change Z (2 * c - (2 * c - t)) = Z t
      have : 2 * c - (2 * c - t) = t := by ring
      rw [this]
    rw [aeyJ] at habs
    have h_sub : (2 * c - t) - c = c - t := by ring
    rw [h_sub] at habs
    have h_mono : M * (c - t) ≤ M * (β - α) := by
      apply mul_le_mul_of_nonneg_left _ aRD
      linarith [hc_mem.2, ht.1]
    have nF4 : Real.exp (M * (c - t)) ≤ Real.exp (M * (β - α)) :=
      Real.exp_le_exp.mpr h_mono
    calc ‖Z t‖ ≤ ‖Z c‖ * Real.exp (M * (c - t)) := habs
      _ ≤ ‖Z c‖ * Real.exp (M * (β - α)) :=
          mul_le_mul_of_nonneg_left nF4 (norm_nonneg _)
omit [Qx G] in
theorem nF8
    {A₁ A₂ : ℝ → (G →L[ℝ] G)} {Z₁ Z₂ : ℝ → G} {h₀ β K η : ℝ}
    (dwt : 0 ≤ K)
    (nF9 : Qi Z₁ (Icc h₀ β))
    (nGa : Qi Z₂ (Icc h₀ β))
    (gjc : ∀ t ∈ Icc h₀ β, Qm Z₁ (A₁ t (Z₁ t)) t)
    (gjd : ∀ t ∈ Icc h₀ β, Qm Z₂ (A₂ t (Z₂ t)) t)
    (dja : ∀ t ∈ Icc h₀ β, ‖A₁ t‖ ≤ K)
    (g4b : ∀ t ∈ Icc h₀ β, ‖(A₂ t - A₁ t) (Z₂ t)‖ ≤ η)
    (t : ℝ) (ht : t ∈ Icc h₀ β) :
    ‖Z₁ t - Z₂ t‖ ≤ gronwallBound ‖Z₁ h₀ - Z₂ h₀‖ K η (t - h₀) := by
  let v : ℝ → G → G := fun s y => A₁ s y
  let Knn : ℝ≥0 := ⟨K, dwt⟩
  have jbK : ∀ s ∈ Ico h₀ β, LipschitzOnWith Knn (v s) (univ : Set G) := by
    intro s hs
    have h_lip : Qy Knn (A₁ s) :=
      (A₁ s).lipschitzWith_of_opNorm_le (dja s (Ico_subset_Icc_self hs))
    exact h_lip.lipschitzOnWith
  have aeyK : ∀ s ∈ Ico h₀ β, Qh Z₁ (A₁ s (Z₁ s)) (Ici s) s :=
    fun s hs => (gjc s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have aeyL : ∀ s ∈ Ico h₀ β, Qh Z₂ (A₂ s (Z₂ s)) (Ici s) s :=
    fun s hs => (gjd s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have f_bound : ∀ s ∈ Ico h₀ β, dist (A₁ s (Z₁ s)) (v s (Z₁ s)) ≤ 0 := by
    intro s _; change dist (A₁ s (Z₁ s)) (A₁ s (Z₁ s)) ≤ 0; rw [dist_self]
  have g_bound : ∀ s ∈ Ico h₀ β, dist (A₂ s (Z₂ s)) (v s (Z₂ s)) ≤ η := by
    intro s hs
    have hsmem : s ∈ Icc h₀ β := Ico_subset_Icc_self hs
    change dist (A₂ s (Z₂ s)) (A₁ s (Z₂ s)) ≤ η
    rw [dist_eq_norm]
    have h_eq : A₂ s (Z₂ s) - A₁ s (Z₂ s) = (A₂ s - A₁ s) (Z₂ s) := by
      simp [sub_apply]
    rw [h_eq]
    exact g4b s hsmem
  have hres := dist_le_of_approx_trajectories_ODE_of_mem (v := v) (s := fun _ => univ)
    (K := Knn) (f := Z₁) (g := Z₂) (f' := fun s => A₁ s (Z₁ s))
    (g' := fun s => A₂ s (Z₂ s))
    (a := h₀) (b := β) (εf := 0) (εg := η) (δ := ‖Z₁ h₀ - Z₂ h₀‖)
    jbK nF9 aeyK f_bound (fun _ _ => mem_univ _)
    nGa aeyL g_bound (fun _ _ => mem_univ _)
    (by rw [dist_eq_norm])
  have := hres t ht
  rw [dist_eq_norm] at this
  rw [zero_add] at this
  exact this
omit [Qx G] in
theorem sf9
    {A₁ A₂ : ℝ → (G →L[ℝ] G)} {Z₁ Z₂ : ℝ → G} {α h₀ K η : ℝ}
    (hαh₀ : α ≤ h₀) (dwt : 0 ≤ K)
    (nF9 : Qi Z₁ (Icc α h₀))
    (nGa : Qi Z₂ (Icc α h₀))
    (gjc : ∀ t ∈ Icc α h₀, Qm Z₁ (A₁ t (Z₁ t)) t)
    (gjd : ∀ t ∈ Icc α h₀, Qm Z₂ (A₂ t (Z₂ t)) t)
    (dja : ∀ t ∈ Icc α h₀, ‖A₁ t‖ ≤ K)
    (g4b : ∀ t ∈ Icc α h₀, ‖(A₂ t - A₁ t) (Z₂ t)‖ ≤ η)
    (t : ℝ) (ht : t ∈ Icc α h₀) :
    ‖Z₁ t - Z₂ t‖ ≤ gronwallBound ‖Z₁ h₀ - Z₂ h₀‖ K η (h₀ - t) := by
  set W₁ : ℝ → G := fun s => Z₁ (2 * h₀ - s)
  set W₂ : ℝ → G := fun s => Z₂ (2 * h₀ - s)
  set B₁ : ℝ → (G →L[ℝ] G) := fun s => -A₁ (2 * h₀ - s)
  set B₂ : ℝ → (G →L[ℝ] G) := fun s => -A₂ (2 * h₀ - s)
  have afI0 : h₀ ≤ 2 * h₀ - α := by linarith
  have dwu : ∀ s ∈ Icc h₀ (2 * h₀ - α), 2 * h₀ - s ∈ Icc α h₀ := by
    intro s hs
    refine ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have aeyM : Qi W₁ (Icc h₀ (2 * h₀ - α)) := by
    apply ContinuousOn.comp nF9 (s := Icc h₀ (2 * h₀ - α))
      (t := Icc α h₀) (f := fun s => 2 * h₀ - s)
    · exact (continuous_const.sub continuous_id).continuousOn
    · exact dwu
  have aeyN : Qi W₂ (Icc h₀ (2 * h₀ - α)) := by
    apply ContinuousOn.comp nGa (s := Icc h₀ (2 * h₀ - α))
      (t := Icc α h₀) (f := fun s => 2 * h₀ - s)
    · exact (continuous_const.sub continuous_id).continuousOn
    · exact dwu
  have aeyO : ∀ s ∈ Icc h₀ (2 * h₀ - α), Qm W₁ (B₁ s (W₁ s)) s := by
    intro s hs
    have hd : Qm Z₁ (A₁ (2 * h₀ - s) (Z₁ (2 * h₀ - s))) (2 * h₀ - s) :=
      gjc (2 * h₀ - s) (dwu s hs)
    have h_chain : Qm (fun s => 2 * h₀ - s) (-1 : ℝ) s := by
      have h := (hasDerivAt_const s (2 * h₀)).sub (hasDerivAt_id s)
      have hfun : (fun _ : ℝ => 2 * h₀) - id = fun r => 2 * h₀ - r := by
        funext r
        rfl
      rw [hfun, zero_sub] at h
      exact h
    have hd' : Qm (Z₁ ∘ (fun s => 2 * h₀ - s))
        ((-1 : ℝ) • A₁ (2 * h₀ - s) (Z₁ (2 * h₀ - s))) s := hd.scomp s h_chain
    have aeyP : (Z₁ ∘ (fun s => 2 * h₀ - s)) = W₁ := rfl
    rw [aeyP] at hd'
    have aeyQ : W₁ s = Z₁ (2 * h₀ - s) := rfl
    have aeyR : B₁ s = -A₁ (2 * h₀ - s) := rfl
    have h_eq : ((-1 : ℝ) • A₁ (2 * h₀ - s) (Z₁ (2 * h₀ - s)) : G) = B₁ s (W₁ s) := by
      rw [aeyR, aeyQ, neg_apply, neg_one_smul]
    rw [h_eq] at hd'
    exact hd'
  have aeyS : ∀ s ∈ Icc h₀ (2 * h₀ - α), Qm W₂ (B₂ s (W₂ s)) s := by
    intro s hs
    have hd : Qm Z₂ (A₂ (2 * h₀ - s) (Z₂ (2 * h₀ - s))) (2 * h₀ - s) :=
      gjd (2 * h₀ - s) (dwu s hs)
    have h_chain : Qm (fun s => 2 * h₀ - s) (-1 : ℝ) s := by
      have h := (hasDerivAt_const s (2 * h₀)).sub (hasDerivAt_id s)
      have hfun : (fun _ : ℝ => 2 * h₀) - id = fun r => 2 * h₀ - r := by
        funext r
        rfl
      rw [hfun, zero_sub] at h
      exact h
    have hd' : Qm (Z₂ ∘ (fun s => 2 * h₀ - s))
        ((-1 : ℝ) • A₂ (2 * h₀ - s) (Z₂ (2 * h₀ - s))) s := hd.scomp s h_chain
    have aeyT : (Z₂ ∘ (fun s => 2 * h₀ - s)) = W₂ := rfl
    rw [aeyT] at hd'
    have aeyU : W₂ s = Z₂ (2 * h₀ - s) := rfl
    have aeyV : B₂ s = -A₂ (2 * h₀ - s) := rfl
    have h_eq : ((-1 : ℝ) • A₂ (2 * h₀ - s) (Z₂ (2 * h₀ - s)) : G) = B₂ s (W₂ s) := by
      rw [aeyV, aeyU, neg_apply, neg_one_smul]
    rw [h_eq] at hd'
    exact hd'
  have aeyW : ∀ s ∈ Icc h₀ (2 * h₀ - α), ‖B₁ s‖ ≤ K := by
    intro s hs
    change ‖-A₁ (2 * h₀ - s)‖ ≤ K
    rw [norm_neg]
    exact dja _ (dwu s hs)
  have aeyX : ∀ s ∈ Icc h₀ (2 * h₀ - α), ‖(B₂ s - B₁ s) (W₂ s)‖ ≤ η := by
    intro s hs
    have h_in : 2 * h₀ - s ∈ Icc α h₀ := dwu s hs
    have h_eq : B₂ s - B₁ s = -(A₂ (2 * h₀ - s) - A₁ (2 * h₀ - s)) := by
      change -A₂ (2 * h₀ - s) - (-A₁ (2 * h₀ - s)) =
        -(A₂ (2 * h₀ - s) - A₁ (2 * h₀ - s))
      abel
    rw [h_eq]
    have hW₂s : W₂ s = Z₂ (2 * h₀ - s) := rfl
    rw [hW₂s, neg_apply, norm_neg]
    exact g4b _ h_in
  have hres := nF8 (A₁ := B₁) (A₂ := B₂) (Z₁ := W₁) (Z₂ := W₂)
    (h₀ := h₀) (β := 2 * h₀ - α) (K := K) (η := η) dwt
    aeyM aeyN aeyO aeyS aeyW aeyX (2 * h₀ - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have aeyZ : ‖W₁ h₀ - W₂ h₀‖ = ‖Z₁ h₀ - Z₂ h₀‖ := by
    have hW₁h : W₁ h₀ = Z₁ h₀ := by
      change Z₁ (2 * h₀ - h₀) = Z₁ h₀
      have : 2 * h₀ - h₀ = h₀ := by ring
      rw [this]
    have hW₂h : W₂ h₀ = Z₂ h₀ := by
      change Z₂ (2 * h₀ - h₀) = Z₂ h₀
      have : 2 * h₀ - h₀ = h₀ := by ring
      rw [this]
    rw [hW₁h, hW₂h]
  have aey2 : W₁ (2 * h₀ - t) - W₂ (2 * h₀ - t) = Z₁ t - Z₂ t := by
    change Z₁ (2 * h₀ - (2 * h₀ - t)) - Z₂ (2 * h₀ - (2 * h₀ - t)) = Z₁ t - Z₂ t
    have h_eq : 2 * h₀ - (2 * h₀ - t) = t := by ring
    rw [h_eq]
  have jbL : 2 * h₀ - t - h₀ = h₀ - t := by ring
  rw [jbL, aeyZ] at hres
  have cFG : ‖W₁ (2 * h₀ - t) - W₂ (2 * h₀ - t)‖ = ‖Z₁ t - Z₂ t‖ := by
    rw [aey2]
  rw [cFG] at hres
  exact hres
theorem jbM
    {F G : Type*} [Ql F] [Ql G] [Qu ℝ G] [Qx G]
    {A : F → ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {Z₀ : F → G}
    {a b : ℝ} (aJq : h₀ ∈ Set.Ioo a b)
    {U : Set F} (hU : IsOpen U)
    (arH : Qi (Function.uncurry A) (U ×ˢ Set.Ioo a b))
    (bdg : Qi Z₀ U) :
    Qi
      (Function.uncurry (ayJ A a b h₀ Z₀))
      (U ×ˢ Set.Ioo a b) := by
  set Z : F → ℝ → G := ayJ A a b h₀ Z₀ with el0
  have aey3 : ∀ x ∈ U, g4c A a b h₀ Z₀ x := fun x hx =>
    nGc aJq arH hx
  have cXM : ∀ x ∈ U, ∀ t ∈ Ioo a b, Qm (Z x) (A x t (Z x t)) t := by
    intro x hx t ht
    exact nGd A a b h₀ Z₀ (aey3 x hx) ht
  have nGe : ∀ x ∈ U, Qi (Z x) (Ioo a b) := by
    intro x hx t ht
    exact ((cXM x hx t ht).continuousAt).continuousWithinAt
  have dLx : ∀ x, Z x h₀ = Z₀ x := fun x => epp A a b h₀ Z₀ x
  have dLy : IsOpen (U ×ˢ Set.Ioo a b : Set (F × ℝ)) := hU.prod isOpen_Ioo
  refine IsOpen.continuousOn_iff dLy |>.mpr ?_
  rintro ⟨x₀, t₀⟩ hp
  obtain ⟨hx₀U, ht₀⟩ := hp
  rw [Metric.continuousAt_iff]
  intro ε hε
  set α : ℝ := (a + min t₀ h₀) / 2 with cXK
  set β : ℝ := (b + max t₀ h₀) / 2 with fBk
  have e7I : α < min t₀ h₀ := by
    rw [cXK]
    have := lt_min ht₀.1 aJq.1
    linarith
  have jbN : a < α := by
    rw [cXK]
    have := lt_min ht₀.1 aJq.1
    linarith
  have e7J : max t₀ h₀ < β := by
    rw [fBk]
    have := max_lt ht₀.2 aJq.2
    linarith
  have jbO : β < b := by
    rw [fBk]
    have := max_lt ht₀.2 aJq.2
    linarith
  have aey4 : α ≤ t₀ := le_of_lt (lt_of_lt_of_le e7I (min_le_left _ _))
  have dwv : α ≤ h₀ := le_of_lt (lt_of_lt_of_le e7I (min_le_right _ _))
  have aey5 : t₀ ≤ β := le_of_lt (lt_of_le_of_lt (le_max_left _ _) e7J)
  have d11 : h₀ ≤ β := le_of_lt (lt_of_le_of_lt (le_max_right _ _) e7J)
  have gje : α ≤ β := le_trans dwv d11
  have c6J : Icc α β ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le jbN hs.1, lt_of_le_of_lt hs.2 jbO⟩
  have afI1 : t₀ ∈ Icc α β := ⟨aey4, aey5⟩
  have gjf : h₀ ∈ Icc α β := ⟨dwv, d11⟩
  have nGf : Qe (Icc α β) := isCompact_Icc
  obtain ⟨M, aRD, sgb⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc α β, ‖A x₀ s‖ ≤ M := by
    have aey6 : Qi (A x₀) (Icc α β) := by
      have aey7 : Qi (A x₀) (Ioo a b) :=
        ContinuousOn.uncurry_left x₀ hx₀U arH
      exact aey7.mono (fun s hs => c6J hs)
    have aey8 : Qi (fun s => ‖A x₀ s‖) (Icc α β) :=
      continuous_norm.comp_continuousOn aey6
    have hne : (Icc α β).Nonempty := ⟨h₀, gjf⟩
    rcases nGf.exists_isMaxOn hne aey8 with ⟨τ, _, nGg⟩
    exact ⟨‖A x₀ τ‖, norm_nonneg _, fun s hs => nGg hs⟩
  have sgc : IsOpen (U ×ˢ Set.Ioo a b : Set (F × ℝ)) := dLy
  have aey9 : IsOpen
      {q : F × ℝ | q.1 ∈ U ∧ q.2 ∈ Ioo a b ∧ ‖A q.1 q.2‖ < M + 1} := by
    set nGh : F × ℝ → ℝ := fun p => ‖A p.1 p.2‖
    have aeza : Qi nGh (U ×ˢ Set.Ioo a b) :=
      continuous_norm.comp_continuousOn arH
    have nGi : IsOpen ((U ×ˢ Set.Ioo a b) ∩ nGh ⁻¹' Set.Iio (M + 1)) :=
      aeza.isOpen_inter_preimage sgc isOpen_Iio
    have h_eq : {q : F × ℝ | q.1 ∈ U ∧ q.2 ∈ Ioo a b ∧ ‖A q.1 q.2‖ < M + 1} =
        (U ×ˢ Set.Ioo a b) ∩ nGh ⁻¹' Set.Iio (M + 1) := by
      ext q
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [h_eq]
    exact nGi
  have aezb : ({x₀} : Set F) ×ˢ Icc α β ⊆
      {q : F × ℝ | q.1 ∈ U ∧ q.2 ∈ Ioo a b ∧ ‖A q.1 q.2‖ < M + 1} := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [Set.mem_singleton_iff] at hq1
    subst hq1
    refine ⟨hx₀U, c6J hq2, ?_⟩
    exact lt_of_le_of_lt (sgb q.2 hq2) (by linarith)
  obtain ⟨W₀, V, aezc, _hV_open, aezd, aeze, aezf⟩ :=
    generalized_tube_lemma isCompact_singleton nGf aey9 aezb
  have aezg : x₀ ∈ W₀ := aezd (Set.mem_singleton x₀)
  set dDJ : Set F := W₀ ∩ U with afI2
  have aezh : IsOpen dDJ := aezc.inter hU
  have aezi : x₀ ∈ dDJ := ⟨aezg, hx₀U⟩
  have sgd : dDJ ⊆ U := fun x hx => hx.2
  have sge : ∀ x ∈ dDJ, ∀ s ∈ Icc α β, ‖A x s‖ ≤ M + 1 := by
    intro x hx s hs
    have aezj : x ∈ W₀ := hx.1
    have hs_V : s ∈ V := aeze hs
    have nGj : (x, s) ∈ W₀ ×ˢ V := ⟨aezj, hs_V⟩
    have := aezf nGj
    exact le_of_lt this.2.2
  set K : ℝ := M + 1 with giO
  have dwt : 0 ≤ K := by rw [giO]; linarith
  have aezl : ∀ x ∈ dDJ, ∀ t ∈ Icc α β,
      ‖Z x t‖ ≤ ‖Z₀ x‖ * Real.exp (K * (β - α)) := by
    intro x hx t ht
    have aezm : Z x h₀ = Z₀ x := dLx x
    have aezn : ∀ s ∈ Ioo a b, Qm (Z x) (A x s (Z x s)) s :=
      cXM x (sgd hx)
    have habs := aeyz (A := A x) (a := a) (b := b) (α := α) (β := β)
      (c := h₀) (M := K) gje jbN jbO gjf dwt
      (fun s hs => sge x hx s hs) aezn t ht
    rw [aezm] at habs
    exact habs
  set T : ℝ := β - α with fA8
  have afI3 : 0 ≤ T := by rw [fA8]; linarith
  have aezo : gronwallBound 0 K 0 T = 0 := by simp [gronwallBound_ε0_δ0]
  have hK_pos : 0 < K := by rw [giO]; linarith
  have g4d : K ≠ 0 := ne_of_gt hK_pos
  have aezp : Ja (fun p : ℝ × ℝ => gronwallBound p.1 K p.2 T) := by
    simp only [gronwallBound_of_K_ne_0 g4d]
    fun_prop
  have sgf : Tendsto (fun p : ℝ × ℝ => gronwallBound p.1 K p.2 T)
      (𝓝 (0, 0)) (𝓝 0) := by
    have := aezp.continuousAt (x := (0, 0))
    rw [ContinuousAt, aezo] at this
    exact this
  rw [Metric.tendsto_nhds] at sgf
  obtain ⟨ρ, giT, sgg⟩ := Metric.mem_nhds_iff.mp (sgf (ε / 2) (by linarith))
  set d12 : ℝ := ρ / 2 with nGk
  set cxM : ℝ := ρ / 2 with nGl
  have sgh : 0 < d12 := by rw [nGk]; linarith
  have kDn : 0 < cxM := by rw [nGl]; linarith
  have afI4 : ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η → δ < d12 → η < cxM →
      gronwallBound δ K η T < ε / 2 := by
    intro δ η kDo kDp hδ_lt aezq
    have aezr : (δ, η) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      have h1 : dist δ 0 < ρ := by
        rw [Real.dist_0_eq_abs, abs_of_nonneg kDo]
        exact lt_of_lt_of_le hδ_lt (by rw [nGk]; linarith)
      have h2 : dist η 0 < ρ := by
        rw [Real.dist_0_eq_abs, abs_of_nonneg kDp]
        exact lt_of_lt_of_le aezq (by rw [nGl]; linarith)
      exact max_lt h1 h2
    have hd := sgg aezr
    simp only [Set.mem_ofPred_eq] at hd
    rw [Real.dist_0_eq_abs] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  set R' : ℝ := (‖Z₀ x₀‖ + 1) * Real.exp (K * T) with scH
  have jaW : 0 < R' := by
    rw [scH]
    apply mul_pos
    · linarith [norm_nonneg (Z₀ x₀)]
    · exact Real.exp_pos _
  set dLz : ℝ := cxM / (R' + 1) with aezs
  have sgi : 0 < dLz := div_pos kDn (by linarith)
  set g : F × ℝ → ℝ := fun p => ‖A p.1 p.2 - A x₀ p.2‖
  have hg_cont : Qi g (U ×ˢ Set.Ioo a b) := by
    have e7t : Qi (fun p : F × ℝ => A x₀ p.2) (U ×ˢ Set.Ioo a b) := by
      have aezt : Qi (A x₀) (Ioo a b) :=
        ContinuousOn.uncurry_left x₀ hx₀U arH
      exact aezt.comp continuousOn_snd (fun _ hp => hp.2)
    have : Qi (fun p : F × ℝ => A p.1 p.2 - A x₀ p.2) (U ×ˢ Set.Ioo a b) :=
      arH.sub e7t
    exact continuous_norm.comp_continuousOn this
  have aezu : ∀ s, g (x₀, s) = 0 := fun s => by
    change ‖A x₀ s - A x₀ s‖ = 0
    rw [sub_self, norm_zero]
  have aezv : IsOpen
      {p : F × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioo a b ∧ g p < dLz} := by
    have nGi : IsOpen ((U ×ˢ Set.Ioo a b) ∩ g ⁻¹' Set.Iio dLz) :=
      hg_cont.isOpen_inter_preimage sgc isOpen_Iio
    have h_eq : {p : F × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioo a b ∧ g p < dLz} =
        (U ×ˢ Set.Ioo a b) ∩ g ⁻¹' Set.Iio dLz := by
      ext p; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [h_eq]
    exact nGi
  have aezw : ({x₀} : Set F) ×ˢ Icc α β ⊆
      {p : F × ℝ | p.1 ∈ U ∧ p.2 ∈ Ioo a b ∧ g p < dLz} := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Set.mem_singleton_iff] at hp1; subst hp1
    refine ⟨hx₀U, c6J hp2, ?_⟩
    rw [aezu]; exact sgi
  obtain ⟨W₁, V₁, aezx, _hV₁_open, aezy, aezz, aezA⟩ :=
    generalized_tube_lemma isCompact_singleton nGf aezv aezw
  have aezB : x₀ ∈ W₁ := aezy (Set.mem_singleton x₀)
  have sgj : ContinuousAt Z₀ x₀ := (bdg x₀ hx₀U).continuousAt (hU.mem_nhds hx₀U)
  have aezC : ∀ᶠ x in 𝓝 x₀, ‖Z₀ x - Z₀ x₀‖ < d12 := by
    have sgk : Tendsto (fun x => Z₀ x - Z₀ x₀) (𝓝 x₀) (𝓝 0) := by
      have h_tendsto : Tendsto Z₀ (𝓝 x₀) (𝓝 (Z₀ x₀)) := sgj
      have := h_tendsto.sub (tendsto_const_nhds (x := Z₀ x₀))
      simpa using this
    rw [Metric.tendsto_nhds] at sgk
    have := sgk d12 sgh
    filter_upwards [this] with x hx
    have h_eq : dist (Z₀ x - Z₀ x₀) 0 = ‖Z₀ x - Z₀ x₀‖ := by
      rw [dist_zero_right]
    rwa [h_eq] at hx
  have aezD : ∀ᶠ x in 𝓝 x₀, ‖Z₀ x‖ < ‖Z₀ x₀‖ + 1 := by
    have i96 : ContinuousAt (fun x => ‖Z₀ x‖) x₀ :=
      continuous_norm.continuousAt.comp sgj
    have aezE : ‖Z₀ x₀‖ < ‖Z₀ x₀‖ + 1 := by linarith
    have h_open : IsOpen {y : ℝ | y < ‖Z₀ x₀‖ + 1} := isOpen_Iio
    have hmem : ‖Z₀ x₀‖ ∈ {y : ℝ | y < ‖Z₀ x₀‖ + 1} := aezE
    exact i96.preimage_mem_nhds (h_open.mem_nhds hmem)
  obtain ⟨aezF, aezG, aezH, aezI⟩ := _root_.mem_nhds_iff.mp aezC
  obtain ⟨aezJ, aezK, aezL, aezM⟩ := _root_.mem_nhds_iff.mp aezD
  set e7K : Set F := dDJ ∩ W₁ ∩ aezF ∩ aezJ with afI5
  have aezN : IsOpen e7K :=
    ((aezh.inter aezx).inter aezH).inter aezL
  have aezO : x₀ ∈ e7K :=
    ⟨⟨⟨aezi, aezB⟩, aezI⟩, aezM⟩
  have nGm : e7K ⊆ dDJ := fun x hx => hx.1.1.1
  have aezP : e7K ⊆ U := fun x hx => sgd (nGm hx)
  have aezQ : ∀ x ∈ e7K, ‖Z₀ x - Z₀ x₀‖ < d12 :=
    fun x hx => aezG hx.1.2
  have aezR : ∀ x ∈ e7K, ‖Z₀ x‖ < ‖Z₀ x₀‖ + 1 :=
    fun x hx => aezK hx.2
  have aezS : ∀ x ∈ e7K, ∀ s ∈ Icc α β, ‖A x s - A x₀ s‖ < dLz := by
    intro x hx s hs
    have aezT : x ∈ W₁ := hx.1.1.2
    have aezU : s ∈ V₁ := aezz hs
    have nGj : (x, s) ∈ W₁ ×ˢ V₁ := ⟨aezT, aezU⟩
    exact (aezA nGj).2.2
  have aezV : ∀ x ∈ e7K, ∀ t ∈ Icc α β,
      ‖Z x t - Z x₀ t‖ ≤ gronwallBound ‖Z₀ x - Z₀ x₀‖ K cxM |t - h₀| := by
    intro x hx t ht
    have hxU : x ∈ U := aezP hx
    have aezW : ∀ s ∈ Icc α β, ‖Z x s‖ ≤ R' := by
      intro s hs
      have aezX := aezl x (nGm hx) s hs
      have aezY : ‖Z₀ x‖ < ‖Z₀ x₀‖ + 1 := aezR x hx
      have aezZ : 0 < Real.exp (K * T) := Real.exp_pos _
      have h_bound : ‖Z₀ x‖ * Real.exp (K * T) ≤ (‖Z₀ x₀‖ + 1) * Real.exp (K * T) :=
        mul_le_mul_of_nonneg_right aezY.le aezZ.le
      exact le_trans aezX h_bound
    have jbP : ∀ s ∈ Icc α β, ‖A x s‖ ≤ K :=
      fun s hs => sge x (nGm hx) s hs
    have sgl : ∀ s ∈ Icc α β, ‖A x₀ s‖ ≤ K :=
      fun s hs => le_trans (sgb s hs) (by linarith)
    have sgm : Qi (Z x) (Icc α β) := by
      intro s hs; exact (nGe x hxU s (c6J hs)).mono (fun u hu => c6J hu)
    have sgo : Qi (Z x₀) (Icc α β) := by
      intro s hs; exact (nGe x₀ hx₀U s (c6J hs)).mono (fun u hu => c6J hu)
    have sgp : ∀ s ∈ Icc α β, Qm (Z x) (A x s (Z x s)) s :=
      fun s hs => cXM x hxU s (c6J hs)
    have sgq : ∀ s ∈ Icc α β, Qm (Z x₀) (A x₀ s (Z x₀ s)) s :=
      fun s hs => cXM x₀ hx₀U s (c6J hs)
    have sgr : ∀ s ∈ Icc α β, ‖(A x s - A x₀ s) (Z x s)‖ ≤ cxM := by
      intro s hs
      have h1 : ‖(A x s - A x₀ s) (Z x s)‖ ≤ ‖A x s - A x₀ s‖ * ‖Z x s‖ :=
        (A x s - A x₀ s).le_opNorm _
      have h2 : ‖A x s - A x₀ s‖ * ‖Z x s‖ ≤ dLz * R' := by
        have aez0 : ‖A x s - A x₀ s‖ < dLz := aezS x hx s hs
        have aez1 : ‖Z x s‖ ≤ R' := aezW s hs
        have aez2 : 0 ≤ ‖Z x s‖ := norm_nonneg _
        have afI6 : 0 ≤ ‖A x s - A x₀ s‖ := norm_nonneg _
        have aez3 : 0 ≤ dLz := le_of_lt sgi
        have afI7 : 0 ≤ R' := le_of_lt jaW
        calc ‖A x s - A x₀ s‖ * ‖Z x s‖
            ≤ dLz * ‖Z x s‖ := mul_le_mul_of_nonneg_right aez0.le aez2
          _ ≤ dLz * R' := mul_le_mul_of_nonneg_left aez1 aez3
      have h3 : dLz * R' ≤ cxM := by
        rw [aezs]
        rw [div_mul_eq_mul_div, mul_comm]
        rw [div_le_iff₀ (by linarith)]
        have afI8 : 0 ≤ R' := le_of_lt jaW
        have aez4 : 0 ≤ cxM := le_of_lt kDn
        have h_le : R' ≤ R' + 1 := by linarith
        calc R' * cxM ≤ (R' + 1) * cxM :=
              mul_le_mul_of_nonneg_right h_le aez4
          _ = cxM * (R' + 1) := by ring
      linarith
    rcases le_total h₀ t with hht | hth
    · have aez5 : h₀ ≤ t := hht
      have aez6 : Qi (Z x₀) (Icc h₀ β) := by
        intro s hs
        exact (sgo s ⟨le_trans dwv hs.1, hs.2⟩).mono
          (fun u hu => ⟨le_trans dwv hu.1, hu.2⟩)
      have aez7 : Qi (Z x) (Icc h₀ β) := by
        intro s hs
        exact (sgm s ⟨le_trans dwv hs.1, hs.2⟩).mono
          (fun u hu => ⟨le_trans dwv hu.1, hu.2⟩)
      have aez8 : ∀ s ∈ Icc h₀ β, Qm (Z x₀) (A x₀ s (Z x₀ s)) s :=
        fun s hs => sgq s ⟨le_trans dwv hs.1, hs.2⟩
      have aez9 : ∀ s ∈ Icc h₀ β, Qm (Z x) (A x s (Z x s)) s :=
        fun s hs => sgp s ⟨le_trans dwv hs.1, hs.2⟩
      have aeAa : ∀ s ∈ Icc h₀ β, ‖A x₀ s‖ ≤ K :=
        fun s hs => sgl s ⟨le_trans dwv hs.1, hs.2⟩
      have aeAb : ∀ s ∈ Icc h₀ β, ‖(A x s - A x₀ s) (Z x s)‖ ≤ cxM :=
        fun s hs => sgr s ⟨le_trans dwv hs.1, hs.2⟩
      have hres := nF8 (A₁ := A x₀) (A₂ := A x) (Z₁ := Z x₀) (Z₂ := Z x)
        dwt aez6 aez7 aez8 aez9
        aeAa aeAb t ⟨aez5, ht.2⟩
      have gjg : ‖Z x₀ h₀ - Z x h₀‖ = ‖Z₀ x - Z₀ x₀‖ := by
        rw [dLx x, dLx x₀]
        rw [← norm_neg]; congr 1; abel
      rw [gjg] at hres
      have cXF : ‖Z x t - Z x₀ t‖ = ‖Z x₀ t - Z x t‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [cXF]
      have h_abs : |t - h₀| = t - h₀ := abs_of_nonneg (by linarith)
      rw [h_abs]
      exact hres
    · have aeAc : t ≤ h₀ := hth
      have aeAd : Qi (Z x₀) (Icc α h₀) := by
        intro s hs
        exact (sgo s ⟨hs.1, le_trans hs.2 d11⟩).mono
          (fun u hu => ⟨hu.1, le_trans hu.2 d11⟩)
      have aeAe : Qi (Z x) (Icc α h₀) := by
        intro s hs
        exact (sgm s ⟨hs.1, le_trans hs.2 d11⟩).mono
          (fun u hu => ⟨hu.1, le_trans hu.2 d11⟩)
      have aeAf : ∀ s ∈ Icc α h₀, Qm (Z x₀) (A x₀ s (Z x₀ s)) s :=
        fun s hs => sgq s ⟨hs.1, le_trans hs.2 d11⟩
      have aeAg : ∀ s ∈ Icc α h₀, Qm (Z x) (A x s (Z x s)) s :=
        fun s hs => sgp s ⟨hs.1, le_trans hs.2 d11⟩
      have aeAh : ∀ s ∈ Icc α h₀, ‖A x₀ s‖ ≤ K :=
        fun s hs => sgl s ⟨hs.1, le_trans hs.2 d11⟩
      have aeAi : ∀ s ∈ Icc α h₀, ‖(A x s - A x₀ s) (Z x s)‖ ≤ cxM :=
        fun s hs => sgr s ⟨hs.1, le_trans hs.2 d11⟩
      have hres := sf9 (A₁ := A x₀) (A₂ := A x) (Z₁ := Z x₀) (Z₂ := Z x)
        dwv dwt aeAd aeAe aeAf aeAg
        aeAh aeAi t ⟨ht.1, aeAc⟩
      have gjg : ‖Z x₀ h₀ - Z x h₀‖ = ‖Z₀ x - Z₀ x₀‖ := by
        rw [dLx x, dLx x₀]
        rw [← norm_neg]; congr 1; abel
      rw [gjg] at hres
      have cXF : ‖Z x t - Z x₀ t‖ = ‖Z x₀ t - Z x t‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [cXF]
      have h_abs : |t - h₀| = h₀ - t := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [h_abs]
      exact hres
  have aeAj : Qi (Z x₀) (Ioo a b) := nGe x₀ hx₀U
  have aeAk : ContinuousAt (Z x₀) t₀ :=
    (aeAj t₀ ht₀).continuousAt (isOpen_Ioo.mem_nhds ht₀)
  have sgs : Tendsto (Z x₀) (𝓝 t₀) (𝓝 (Z x₀ t₀)) := aeAk
  rw [Metric.tendsto_nhds] at sgs
  obtain ⟨δ_t, nGn, nGo⟩ :=
    Metric.mem_nhds_iff.mp (sgs (ε / 2) (by linarith))
  obtain ⟨aeAl, aeAm, aeAn⟩ :=
    Metric.isOpen_iff.mp aezN x₀ aezO
  set sgt : ℝ := min δ_t (min (β - t₀) (t₀ - α)) with aeAo
  have aeAp : 0 < sgt := by
    rw [aeAo]
    refine lt_min nGn (lt_min ?_ ?_)
    · linarith [lt_of_le_of_lt (le_max_left _ _) e7J]
    · linarith [lt_of_lt_of_le e7I (min_le_left _ _)]
  set eGq : ℝ := min aeAl sgt with sgu
  have jbQ : 0 < eGq :=
    lt_min aeAm aeAp
  use eGq
  refine ⟨jbQ, ?_⟩
  intro p hp
  obtain ⟨x, t⟩ := p
  rw [Prod.dist_eq] at hp
  have hdx : dist x x₀ < eGq := lt_of_le_of_lt (le_max_left _ _) hp
  have hdt : dist t t₀ < eGq := lt_of_le_of_lt (le_max_right _ _) hp
  have jbR : x ∈ e7K := aeAn
    (Metric.mem_ball.mpr (lt_of_lt_of_le hdx (min_le_left _ _)))
  have aeAq : dist t t₀ < δ_t :=
    lt_of_lt_of_le hdt (le_trans (min_le_right _ _) (min_le_left _ _))
  have sgv : dist t t₀ < β - t₀ :=
    lt_of_lt_of_le hdt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have sgw : dist t t₀ < t₀ - α :=
    lt_of_lt_of_le hdt (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have eGr : t ∈ Icc α β := by
    rw [Real.dist_eq] at sgv sgw
    refine ⟨?_, ?_⟩
    · have := abs_lt.mp sgw
      linarith [this.1]
    · have := abs_lt.mp sgv
      linarith [this.2]
  have h_triangle : ‖Z x t - Z x₀ t₀‖ ≤ ‖Z x t - Z x₀ t‖ + ‖Z x₀ t - Z x₀ t₀‖ := by
    have h_eq : Z x t - Z x₀ t₀ = (Z x t - Z x₀ t) + (Z x₀ t - Z x₀ t₀) := by abel
    rw [h_eq]
    exact norm_add_le _ _
  have aeAr : ‖Z x₀ t - Z x₀ t₀‖ < ε / 2 := by
    have hd := nGo (Metric.mem_ball.mpr aeAq)
    simp only [Set.mem_ofPred_eq] at hd
    rw [dist_eq_norm] at hd
    exact hd
  have hbd := aezV x jbR t eGr
  have nGp : ‖Z₀ x - Z₀ x₀‖ < d12 := aezQ x jbR
  have aeAs : |t - h₀| ≤ T := by
    rw [fA8]
    rcases le_total h₀ t with hht | hth
    · rw [abs_of_nonneg (by linarith)]; linarith [eGr.2, gjf.1]
    · rw [abs_of_nonpos (by linarith)]; linarith [eGr.1, gjf.2]
  have afI9 : 0 ≤ |t - h₀| := abs_nonneg _
  have aeAt : 0 ≤ ‖Z₀ x - Z₀ x₀‖ := norm_nonneg _
  have nBU : 0 ≤ cxM := le_of_lt kDn
  have kDq := gronwallBound_mono aeAt nBU dwt aeAs
  have dYp : ‖Z x t - Z x₀ t‖ ≤ gronwallBound ‖Z₀ x - Z₀ x₀‖ K cxM T :=
    le_trans hbd kDq
  have aeAu : ‖Z x t - Z x₀ t‖ < ε / 2 := by
    have aeAv : gronwallBound ‖Z₀ x - Z₀ x₀‖ K cxM T < ε / 2 := by
      have aeAw : gronwallBound ‖Z₀ x - Z₀ x₀‖ K cxM T ≤
          gronwallBound d12 K cxM T := by
        simp only [gronwallBound_of_K_ne_0 g4d]
        have g3L : 0 < Real.exp (K * T) := Real.exp_pos _
        have aeAx : ‖Z₀ x - Z₀ x₀‖ ≤ d12 := le_of_lt nGp
        have h_mul_le : ‖Z₀ x - Z₀ x₀‖ * Real.exp (K * T) ≤ d12 * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_right aeAx g3L.le
        linarith
      have aeAy : gronwallBound d12 K cxM T < ε / 2 := by
        have aeAz : (d12, cxM) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ := by
          rw [Metric.mem_ball, Prod.dist_eq]
          have h1 : dist d12 0 < ρ := by
            rw [Real.dist_0_eq_abs, abs_of_nonneg (le_of_lt sgh)]
            rw [nGk]; linarith
          have h2 : dist cxM 0 < ρ := by
            rw [Real.dist_0_eq_abs, abs_of_nonneg (le_of_lt kDn)]
            rw [nGl]; linarith
          exact max_lt h1 h2
        have hd := sgg aeAz
        simp only [Set.mem_ofPred_eq] at hd
        rw [Real.dist_0_eq_abs] at hd
        exact lt_of_le_of_lt (le_abs_self _) hd
      exact lt_of_le_of_lt aeAw aeAy
    exact lt_of_le_of_lt dYp aeAv
  have h_dist_eq : dist (Z x t) (Z x₀ t₀) = ‖Z x t - Z x₀ t₀‖ := dist_eq_norm _ _
  change dist (Z x t) (Z x₀ t₀) < ε
  rw [h_dist_eq]
  calc ‖Z x t - Z x₀ t₀‖
      ≤ ‖Z x t - Z x₀ t‖ + ‖Z x₀ t - Z x₀ t₀‖ := h_triangle
    _ < ε / 2 + ε / 2 := add_lt_add aeAu aeAr
    _ = ε := by ring
end nF3
end Poincare.ODE.aOT
end
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
theorem fMI
    {M : Type u} [Qb M] {C : Set M} (hC : Qe C)
    {T K : ℝ} (hT : 0 < T) (f : ℝ → M → ℝ)
    (oC : ∀ x ∈ C, 0 ≤ f 0 x)
    (fq : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, 0 ≤ f t x)
    (hf : Qi (Function.uncurry f) (Icc 0 T ×ˢ C))
    (hsupport : ∀ t ∈ Ioc 0 T, ∀ x ∈ interior C,
      (∀ y ∈ C, f t x ≤ f t y) → f t x < 0 →
      ∀ δ > 0, ∃ ψ : ℝ → ℝ, ∃ v : ℝ,
        ψ t = f t x ∧
        (∀ᶠ s in 𝓝[Icc 0 t] t, f s x ≤ ψ s) ∧
        Qh ψ v (Icc 0 t) t ∧
        -K * f t x - δ ≤ v) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ f t x := by
  intro t ht x hx
  by_contra hbad
  have ctZ : f t x < 0 := lt_of_not_ge hbad
  let q := Real.exp (K * t) * f t x
  have hq : q < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) ctZ
  let ε := -q / (T + 1)
  have hε : 0 < ε := div_pos (neg_pos.mpr hq) (by linarith)
  have cyd : ε * (T + 1) = -q :=
    div_mul_cancel₀ (-q) (ne_of_gt (by linarith : 0 < T + 1))
  let w : ℝ → M → ℝ := fun s y ↦ Real.exp (K * s) * f s y + ε * s
  have ad5d : w t x < 0 := by
    have hlt := mul_lt_mul_of_pos_left (show t < T + 1 by linarith [ht.2]) hε
    change q + ε * t < 0
    linarith
  let S : Set (ℝ × M) := Icc 0 t ×ˢ C
  have hsub : S ⊆ Icc 0 T ×ˢ C :=
    fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, hp.2⟩
  have hwc : Qi (Function.uncurry w) S :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hf.mono hsub)).add (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s, y⟩, hsy, gif⟩ := (isCompact_Icc.prod hC).exists_isMinOn
    (show S.Nonempty from ⟨(0, x), ⟨⟨le_rfl, ht.1⟩, hx⟩⟩) hwc
  change (s ∈ Icc 0 t) ∧ y ∈ C at hsy
  have hwy : w s y < 0 :=
    (gif (show (t, x) ∈ S from ⟨⟨ht.1, le_rfl⟩, hx⟩)).trans_lt ad5d
  have agR : 0 < s := by
    rcases lt_or_eq_of_le hsy.1.1 with hs | hs
    · exact hs
    · have hzero : w s y = f 0 y := by simp [w, ← hs]
      rw [hzero] at hwy
      exact False.elim ((not_lt_of_ge (oC y hsy.2)) hwy)
  have hsJ : s ∈ Icc 0 T := ⟨agR.le, hsy.1.2.trans ht.2⟩
  have oD : ∀ z ∈ C, f s y ≤ f s z := by
    intro z hz
    have h := gif (show (s, z) ∈ S from ⟨⟨agR.le, hsy.1.2⟩, hz⟩)
    change Real.exp (K * s) * f s y + ε * s ≤
      Real.exp (K * s) * f s z + ε * s at h
    exact le_of_mul_le_mul_left (add_le_add_iff_right (ε * s) |>.mp h)
      (Real.exp_pos _)
  have hfneg : f s y < 0 := by
    by_contra h
    have hprod := mul_nonneg (Real.exp_pos (K * s)).le (le_of_not_gt h)
    have htime := mul_nonneg hε.le agR.le
    change Real.exp (K * s) * f s y + ε * s < 0 at hwy
    linarith
  have aB5 : y ∈ interior C := by
    by_contra hn
    exact (not_lt_of_ge (fq s hsJ y ⟨hsy.2, hn⟩)) hfneg
  obtain ⟨ψ, v, hψ, eaN, itL, hv⟩ :=
    hsupport s ⟨agR, hsy.1.2.trans ht.2⟩ y
      aB5 oD hfneg (ε / (2 * Real.exp (K * s))) (by positivity)
  have htime : IsLocalMinOn
      (fun r ↦ Real.exp (K * r) * ψ r + ε * r) (Icc 0 s) s := by
    rw [IsLocalMinOn]
    filter_upwards [eaN, self_mem_nhdsWithin] with r hr hrs
    have hmin := gif (show (r, y) ∈ S from
      ⟨⟨hrs.1, hrs.2.trans hsy.1.2⟩, hsy.2⟩)
    have hle : Real.exp (K * r) * f r y + ε * r ≤
        Real.exp (K * r) * ψ r + ε * r := by
      have := mul_le_mul_of_nonneg_left hr (Real.exp_pos (K * r)).le
      linarith
    calc
      Real.exp (K * s) * ψ s + ε * s =
          Real.exp (K * s) * f s y + ε * s := by rw [hψ]
      _ ≤ Real.exp (K * r) * f r y + ε * r := hmin
      _ ≤ Real.exp (K * r) * ψ r + ε * r := hle
  have hcone : 0 - s ∈ posTangentConeAt (Icc 0 s) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      (by rw [segment_symm, segment_eq_Icc agR.le])
  have eHS : Qm (fun r : ℝ ↦ Real.exp (K * r))
      (Real.exp (K * s) * K) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul K).exp
  have hde : Qh (fun r : ℝ ↦ ε * r) ε (Icc 0 s) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id s).const_mul ε).hasDerivWithinAt)
  have hdw : Qh
      (fun r ↦ Real.exp (K * r) * ψ r + ε * r)
      (Real.exp (K * s) * (v + K * ψ s) + ε) (Icc 0 s) s := by
    convert! (eHS.hasDerivWithinAt.mul itL).add hde using 1
    ring
  have hsign : 0 ≤ (0 - s) *
      (Real.exp (K * s) * (v + K * ψ s) + ε) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using htime.hasFDerivWithinAt_nonneg hdw hcone
  have he : 0 < Real.exp (K * s) := Real.exp_pos _
  have hsum : 0 < v + K * f s y + ε / Real.exp (K * s) := by
    have hle : ε / (2 * Real.exp (K * s)) ≤
        v + K * f s y + ε / Real.exp (K * s) := by
      calc
        ε / (2 * Real.exp (K * s)) =
            (-K * f s y - ε / (2 * Real.exp (K * s))) +
              (K * f s y + ε / Real.exp (K * s)) := by
                field_simp [ne_of_gt he]
                ring
        _ ≤ v + K * f s y + ε / Real.exp (K * s) := by
          nlinarith [hv]
    exact lt_of_lt_of_le (by positivity) hle
  have hpos : 0 < Real.exp (K * s) * (v + K * ψ s) + ε := by
    rw [hψ]
    have heq : Real.exp (K * s) * (v + K * f s y) + ε =
        Real.exp (K * s) * (v + K * f s y + ε / Real.exp (K * s)) := by
      field_simp [ne_of_gt he]
    rw [heq]
    exact mul_pos he hsum
  exact (not_lt_of_ge hsign)
    (mul_neg_of_neg_of_pos (sub_neg.mpr agR) hpos)
end PoincareMT.aaH
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Set
open scoped ContDiff RealInnerProductSpace
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Ql F] [Qu ℝ F] [Qx F]
theorem adT6
    (lam upper H : ℝ) (aq3 : 0 < lam) (j4 : lam ≤ upper) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Qa ℝ ι → Qa ℝ ι →L[ℝ] Qa ℝ ι),
        (∀ x ∈ Metric.closedBall 0 1, ∀ v w,
          inner ℝ (a x v) w = inner ℝ v (a x w)) →
        (∀ x ∈ Metric.closedBall 0 1, ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (a x v) ∧
          inner ℝ v (a x v) ≤ upper * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.closedBall 0 1, ∀ y ∈ Metric.closedBall 0 1,
          ‖a x - a y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      ∀ B : ℝ, 0 ≤ B →
      ∀ (f : Qa ℝ ι × ℝ → F), Qj ℝ ∞ f →
        (∀ p ∈ dLd,
          azY f p = Kernel.a0t (a8R (a p.1))
            (ajI (ajI f) p)) →
        (∀ p ∈ dLd, ‖f p‖ ≤ B) →
      ∀ v w : Qa ℝ ι,
        ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, 1)) y) 0 v w‖ ≤
          C * B * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hlocal⟩ := adT7 (ι := ι) (F := F)
    lam upper aq3 j4
  obtain ⟨c₁, c₂, hc₁, hc₂, hb₁, hb₂⟩ :=
    jj5 (E := Qa ℝ ι)
  obtain ⟨cₜ, _, hcₜ, _, hbₜ, _⟩ := jj5 (E := ℝ)
  obtain ⟨q, hq, hq1, A, hA, jg⟩ := adT8 C
    ((Fintype.card ι : ℝ) ^ 2) H upper c₁ c₂ cₜ hC (sq_nonneg _)
    hH (aq3.le.trans j4) hc₁ hc₂ hcₜ
  refine ⟨512 * A, by positivity, ?_⟩
  intro a hsym hell ha B hB f hf aXY hb v w
  have hcont : Qi (ajI (ajI f))
      dLd :=
    (a5i (a5i hf)).continuous.continuousOn
  have hstep (k : ℕ) (p : Qa ℝ ι × ℝ) (hp : p ∈ dv8 k) :
      ‖ajI (ajI f) p‖ ≤
        (256 * A * B) * (4 : ℝ) ^ k +
          (1 / 8 : ℝ) * eFH (ajI (ajI f)) (k + 1) := by
    let r := cNt k
    let T := q * r ^ 2
    let M := eFH (ajI (ajI f)) (k + 1)
    let g := e7c (p.2 - T) f
    have hr : 0 < r := r6g k
    have hr1 : r ≤ 1 := r6h k
    have hT : 0 < T := by dsimp [T]; positivity
    have hTr : T ≤ r ^ 2 := by
      dsimp [T]
      exact mul_le_of_le_one_left (sq_nonneg _) hq1
    have hM : 0 ≤ M := adT9 hcont _
    have hg : Qj ℝ ∞ g := nyA _ hf
    have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (y : Qa ℝ ι)
        (hy : y ∈ Metric.closedBall p.1 (2 * r)) :
        (y, s + (p.2 - T)) ∈ dv8 (k + 1) := by
      apply adUa k hp hy
      constructor <;> dsimp only [r] at * <;> linarith [hs.1, hs.2]
    have hmem' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (y : Qa ℝ ι)
        (hy : y ∈ Metric.closedBall p.1 (2 * r)) :
        (y, s + (p.2 - T)) ∈ dLd :=
      kAD _ (hmem s hs y hy)
    have cQ {y : Qa ℝ ι} (hy : y ∈ Metric.closedBall p.1 r) :
        y ∈ Metric.closedBall p.1 (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) hy
    have oD (y : Qa ℝ ι) (hy : y ∈ Metric.closedBall p.1 r) :
        y ∈ Metric.closedBall 0 1 :=
      (hmem' T ⟨hT.le, le_rfl⟩ y (cQ hy)).1
    have hp0 : p.1 ∈ Metric.closedBall 0 1 :=
      (kAD k hp).1
    have oR (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (y : Qa ℝ ι)
        (hy : y ∈ Metric.closedBall p.1 r) :
        ‖ajI g (y, s)‖ ≤ 2 * B / r + M * r := by
      rw [show ajI g (y, s) =
        ajI f (y, s + (p.2 - T)) from nyB _ hf _,
        ← b4S hf]
      have sO : Qj ℝ ∞ (fun z => f (z, s + (p.2 - T))) :=
        hf.comp (contDiff_id.prodMk contDiff_const)
      have adUb : Qj ℝ ∞ (fderiv ℝ (fun z => f (z, s + (p.2 - T)))) :=
        sO.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))
      have hDb (z : Qa ℝ ι) (hz : z ∈ Metric.closedBall p.1 (2 * r)) :
          ‖fderiv ℝ (fderiv ℝ (fun z => f (z, s + (p.2 - T)))) z‖ ≤ M := by
        rw [cY3 hf]
        exact kAE hcont (hmem s ⟨hs.1.le, hs.2.le⟩ z hz)
      apply adUc (convex_closedBall p.1 (2 * r))
        hB hM hr (fun z _ => (sO.differentiable (by simp)) z)
        (fun z _ => (adUb.differentiable (by simp)) z)
        (fun z hz => hb _ (hmem' s ⟨hs.1.le, hs.2.le⟩ z hz))
        hDb (cQ hy)
      intro u hu
      calc
        dist (y + r • u) p.1 ≤ dist (y + r • u) y + dist y p.1 := dist_triangle _ _ _
        _ = r + dist y p.1 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr.le, hu, mul_one]
        _ ≤ 2 * r := by change dist y p.1 ≤ r at hy; linarith
    have hpoint : ‖ajI (ajI f) p‖ ≤
        A * B / r ^ 2 + (1 / 8 : ℝ) * M := by
      apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
      intro u z
      have he := hlocal c₁ c₂ cₜ hc₁ hc₂ hcₜ hb₁ hb₂ hbₜ a g hg
        H B (2 * B / r + M * r) M r T hH hB (by positivity) hM hr hT p.1
        (hsym p.1 hp0) (fun v => (hell p.1 hp0 v).1) (fun v => (hell p.1 hp0 v).2)
        (fun y hy => ha y (oD y hy) p.1 hp0)
        (fun s hs y hy => ?_) (fun s hs y hy => hb _ (hmem' s ⟨hs.1.le, hs.2.le⟩ y (cQ hy)))
        oR (fun s hs y hy => ?_) u z
      · rw [adUd, show T + (p.2 - T) = p.2 by ring,
          cY3 hf] at he
        exact he.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (jg r B M hr hr1 hB hM) (norm_nonneg u))
          (norm_nonneg z))
      · rw [adUe _ hf, r6i _ hf]
        exact aXY _ (hmem' s ⟨hs.1.le, hs.2.le⟩ y (cQ hy))
      · rw [r6i _ hf]
        exact kAE hcont (hmem s ⟨hs.1.le, hs.2.le⟩ y (cQ hy))
    convert hpoint using 1
    have hinv := adUf k
    change 256 * A * B * 4 ^ k + (1 / 8 : ℝ) * M =
      A * B / r ^ 2 + (1 / 8 : ℝ) * M
    rw [show A * B / r ^ 2 = A * B * (1 / cNt k ^ 2) by dsimp [r]; ring,
      hinv]
    ring
  have he := adUg hf
    (by positivity : 0 ≤ 256 * A * B) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) * 4 < 1) hstep v w
  convert he using 1
  ring
end Poincare.acI.Interior
end
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
theorem gFI
    {M : Type u} [Qb M] {C : Set M} (hC : Qe C)
    {a b K : ℝ} (hab : a < b) (f v : ℝ → M → ℝ)
    (hf : Qi (Function.uncurry f) (Icc a b ×ˢ C))
    (hderiv : ∀ t ∈ Icc a b, ∀ x ∈ C,
      Qh (fun s ↦ f s x) (v t x) (Icc a b) t)
    (hmin : ∀ t ∈ Ioc a b, ∀ x ∈ C,
      (∀ y ∈ C, f t x ≤ f t y) → f t x < 0 → -K * f t x ≤ v t x)
    (oC : ∀ x ∈ C, 0 ≤ f a x) :
    ∀ t ∈ Icc a b, ∀ x ∈ C, 0 ≤ f t x := by
  have hshift : MapsTo (fun s : ℝ ↦ a + s) (Icc 0 (b - a)) (Icc a b) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hc : Qi (fun p : ℝ × M ↦ f (a + p.1) p.2)
      (Icc 0 (b - a) ×ˢ C) :=
    hf.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨hshift hp.1, hp.2⟩)
  have hd : ∀ s ∈ Icc 0 (b - a), ∀ x ∈ C,
      Qh (fun r ↦ f (a + r) x) (v (a + s) x) (Icc 0 (b - a)) s := by
    intro s hs x hx
    have ha : Qh (fun r : ℝ ↦ a + r) 1 (Icc 0 (b - a)) s := by
      simpa only [id_eq] using ((hasDerivAt_id s).const_add a).hasDerivWithinAt
    simpa only [Function.comp_def, mul_one] using
      (hderiv (a + s) (hshift hs) x hx).comp s ha hshift
  have hm : ∀ s ∈ Ioc 0 (b - a), ∀ x ∈ C,
      (∀ y ∈ C, f (a + s) x ≤ f (a + s) y) → f (a + s) x < 0 →
        -K * f (a + s) x ≤ v (a + s) x := by
    intro s hs x hx mgS hneg
    apply hmin (a + s) (by constructor <;> linarith [hs.1, hs.2]) x hx mgS hneg
  have hi : ∀ x ∈ C, 0 ≤ f (a + 0) x := by simpa only [add_zero] using oC
  have h := jPC hC (K := K) (sub_pos.mpr hab)
    (fun s x ↦ f (a + s) x) (fun s x ↦ v (a + s) x) hc hd hm hi
  intro t ht x hx
  have ht' : t - a ∈ Icc 0 (b - a) := by constructor <;> linarith [ht.1, ht.2]
  have he : a + (t - a) = t := by ring
  simpa only [he] using h (t - a) ht' x hx
theorem uZm
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} {a b K : ℝ} (hab : a < b) (F : bY n M J)
    (_hJ : Icc a b ⊆ J)
    {U C : Set M} (hU : IsOpen U) (hC : Qe C) (hCU : C ⊆ U)
    (f v : ℝ → M → ℝ)
    (hf : Qi (Function.uncurry f) (Icc a b ×ˢ C))
    (hderiv : ∀ t ∈ Icc a b, ∀ x ∈ C,
      Qh (fun s ↦ f s x) (v t x) (Icc a b) t)
    (oC : ∀ x ∈ C, 0 ≤ f a x)
    (hsmooth : ∀ t ∈ Icc a b, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f t) U)
    (fq : ∀ t ∈ Icc a b, ∀ x ∈ C \ interior C, 0 ≤ f t x)
    (aoC : ∀ t ∈ Ioc a b, ∀ x ∈ interior C,
      (F.connection t).laplacian (f t) x - K * f t x ≤ v t x) :
    ∀ t ∈ Icc a b, ∀ x ∈ C, 0 ≤ f t x := by
  apply gFI hC (K := K) hab f v hf hderiv _ oC
  intro t ht x hx hmin hneg
  have aga : x ∈ interior C := by
    by_contra hn
    exact (not_lt_of_ge (fq t ⟨ht.1.le, ht.2⟩ x ⟨hx, hn⟩)) hneg
  have hlocal : IsLocalMin (f t) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp aga] with y hy
    exact hmin y hy
  have ab7 := (F.connection t).eIN
    ((hsmooth t ⟨ht.1.le, ht.2⟩).contMDiffAt (hU.mem_nhds (hCU hx))) hlocal
  have hv := aoC t ht x aga
  linarith
end PoincareMT.aaH
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
private theorem r8o {T t : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    Qr (fun s => F s i) volume 0 t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hi := (e7i hT (fAI hF i)).1
  apply hi.mono_set
  rw [uIcc_of_le ht.1, uIcc_of_le hT]
  exact Icc_subset_Icc le_rfl ht.2
private theorem adZ3 {lambda t : ℝ} {f g : ℝ → ℝ}
    (hf : Qr f volume 0 t) (hg : Qr g volume 0 t) :
    aTq lambda 0 (fun s => f s + g s) t =
      aTq lambda 0 f t + aTq lambda 0 g t := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hF := hf.continuousOn_mul he.continuousOn
  have hG := hg.continuousOn_mul he.continuousOn
  simp only [aTq, zero_add, mul_add]
  rw [intervalIntegral.integral_add hF hG]
  ring
private theorem adZ4 (lambda a t : ℝ) (f : ℝ → ℝ) :
    aTq lambda 0 (fun s => a * f s) t =
      a * aTq lambda 0 f t := by
  simp only [aTq, zero_add]
  have he : (fun s => Real.exp (lambda * s) * (a * f s)) =
      (fun s => a * (Real.exp (lambda * s) * f s)) := by
    funext s
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring
theorem r8j [Countable iota] {T t : ℝ}
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 lambda (F + G) t = aD0 lambda F t + aD0 lambda G t := by
  apply lp.ext
  funext i
  change aD0 lambda (F + G) t i = aD0 lambda F t i +
    aD0 lambda G t i
  rw [e7j (hF.add hG) lambda ht,
    e7j hF lambda ht, e7j hG lambda ht]
  exact adZ3 (r8o hF ht i)
    (r8o hG ht i)
theorem r8k [Countable iota] {T t : ℝ}
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (a : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 lambda (a • F) t = a • aD0 lambda F t := by
  apply lp.ext
  funext i
  change aD0 lambda (a • F) t i = a * aD0 lambda F t i
  rw [e7j (hF.const_smul a) lambda ht,
    e7j hF lambda ht]
  exact adZ4 (lambda i) a t (fun s => F s i)
theorem r8b [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal) :
    bsP lambda (F + G) =ᵐ[aeL T]
      (fun t => bsP lambda F t + bsP lambda G t) := by
  filter_upwards [dOV hT (hF.add hG) lambda,
    dOV hT hF lambda,
    dOV hT hG lambda,
    ae_restrict_mem measurableSet_Ioc] with t hsum hFi hGi hmem
  apply lp.ext
  funext i
  change bsP lambda (F + G) t i = bsP lambda F t i +
    bsP lambda G t i
  rw [hsum i, hFi i, hGi i,
    r8j hF hG lambda (Ioc_subset_Icc_self hmem)]
  change (lambda i : ℝ) * (aD0 lambda F t i + aD0 lambda G t i) = _
  ring
theorem r8c [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (a : ℝ) :
    bsP lambda (a • F) =ᵐ[aeL T]
      (fun t => a • bsP lambda F t) := by
  filter_upwards [dOV hT (hF.const_smul a) lambda,
    dOV hT hF lambda,
    ae_restrict_mem measurableSet_Ioc] with t hsmul hFi hmem
  apply lp.ext
  funext i
  change bsP lambda (a • F) t i = a * bsP lambda F t i
  rw [hsmul i, hFi i, r8k hF lambda a (Ioc_subset_Icc_self hmem)]
  change (lambda i : ℝ) * (a * aD0 lambda F t i) = _
  ring
theorem adZE [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal) :
    a2M lambda (F + G) =ᵐ[aeL T]
      (fun t => a2M lambda F t + a2M lambda G t) := by
  filter_upwards [dOB hT (hF.add hG) lambda,
    dOB hT hF lambda,
    dOB hT hG lambda,
    r8b hT hF hG lambda] with t hsum hFi hGi hgen
  rw [eq_sub_iff_add_eq.mpr hsum, eq_sub_iff_add_eq.mpr hFi,
    eq_sub_iff_add_eq.mpr hGi, hgen]
  simp only [Pi.add_apply]
  abel
theorem adZH [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) (a : ℝ) :
    a2M lambda (a • F) =ᵐ[aeL T]
      (fun t => a • a2M lambda F t) := by
  filter_upwards [dOB hT (hF.const_smul a) lambda,
    dOB hT hF lambda,
    r8c hT hF lambda a] with t hsmul hFi hgen
  rw [eq_sub_iff_add_eq.mpr hsmul, eq_sub_iff_add_eq.mpr hFi, hgen]
  simp only [Pi.smul_apply, smul_sub]
theorem nzC [Countable iota] {T t : ℝ}
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal)
    (hFG : F =ᵐ[aeL T] G) (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 lambda F t = aD0 lambda G t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  apply lp.ext
  funext i
  rw [e7j hF lambda ht, e7j hG lambda ht]
  change aTq (lambda i) 0 (fun s => F s i) t =
    aTq (lambda i) 0 (fun s => G s i) t
  apply adZu (T := T) (f := fun s => F s i) (g := fun s => G s i)
  · rw [uIoc_of_le hT]
    change ∀ᵐ s ∂aeL T, F s i = G s i
    exact hFG.mono (fun s hs => congrArg (fun v : State iota => v i) hs)
  · simpa only [uIcc_of_le hT] using ht
theorem nzy [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal)
    (hFG : F =ᵐ[aeL T] G) :
    bsP lambda F =ᵐ[aeL T] bsP lambda G := by
  filter_upwards [dOV hT hF lambda,
    dOV hT hG lambda,
    ae_restrict_mem measurableSet_Ioc] with t hFi hGi hmem
  apply lp.ext
  funext i
  rw [hFi i, hGi i, nzC hF hG lambda hFG (Ioc_subset_Icc_self hmem)]
theorem r8a [Countable iota] {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (hG : MemLp G 2 (aeL T)) (lambda : iota → NNReal)
    (hFG : F =ᵐ[aeL T] G) :
    a2M lambda F =ᵐ[aeL T] a2M lambda G := by
  filter_upwards [dOB hT hF lambda,
    dOB hT hG lambda,
    nzy hT hF hG lambda hFG, hFG] with t hFi hGi hgen hfg
  rw [eq_sub_iff_add_eq.mpr hFi, eq_sub_iff_add_eq.mpr hGi, hgen, hfg]
end PoincareMT.amv
end
end
section
noncomputable section
open MeasureTheory Set
namespace PoincareMT.amv
theorem fJ8 {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Qr f volume 0 T)
    (hf2 : Qr (fun t => f t ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, f t) ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  rcases eq_or_lt_of_le hT with hzero | hpos
  · subst T
    simp
  let a : ℝ := ∫ t in (0 : ℝ)..T, f t
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (T * f t - a) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _)
  have heq : (∫ t in (0 : ℝ)..T, (T * f t - a) ^ 2) =
      T ^ 2 * (∫ t in (0 : ℝ)..T, f t ^ 2) - 2 * T * a * a + T * a ^ 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..T, T ^ 2 * f t ^ 2 - (2 * T * a) * f t + a ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((hf2.const_mul (T ^ 2)).sub (hf.const_mul (2 * T * a)))
          intervalIntegrable_const,
          intervalIntegral.integral_sub (hf2.const_mul (T ^ 2))
            (hf.const_mul (2 * T * a)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        rfl
  have hprod : 0 ≤ T * (T * (∫ t in (0 : ℝ)..T, f t ^ 2) - a ^ 2) := by
    rw [heq] at hnonneg
    nlinarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hpos)
theorem adZU {E : Type*} [Ql E]
    [Qu ℝ E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : MemLp f 2 (aeL T)) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ^ 2 ≤ T * ∫ t, ‖f t‖ ^ 2 ∂aeL T := by
  obtain ⟨hi, hi2⟩ := e7i hT hf.norm
  have hnorm : ‖∫ t in (0 : ℝ)..T, f t‖ ≤ ∫ t in (0 : ℝ)..T, ‖f t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hT
  have hsq := fJ8 hT hi hi2
  simpa only [intervalIntegral.integral_of_le hT] using
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq
variable {iota : Type*} [Countable iota]
theorem r8i {T t : ℝ} {F : ℝ → State iota}
    (hF : MemLp F 2 (aeL T)) (lambda : iota → NNReal)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖aD0 lambda F t‖ ^ 2 ≤ t * ∫ s, ‖F s‖ ^ 2 ∂aeL T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hD := jqh hT hF lambda
  have adZV : MemLp (a2M lambda F) 2 (aeL t) :=
    hD.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl)
  have hbound := adZU ht.1 adZV
  have hmono : (∫ s, ‖a2M lambda F s‖ ^ 2 ∂aeL t) ≤
      ∫ s, ‖a2M lambda F s‖ ^ 2 ∂aeL T := by
    apply integral_mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    exact (memLp_two_iff_integrable_sq_norm hD.1).mp hD
  have zQ := kZC hT hF lambda
  have hgen : 0 ≤ ∫ s, ‖bsP lambda F s‖ ^ 2 ∂aeL T :=
    integral_nonneg (fun _ => sq_nonneg _)
  have fWE : (∫ s, ‖a2M lambda F s‖ ^ 2 ∂aeL T) ≤
      ∫ s, ‖F s‖ ^ 2 ∂aeL T := by linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left (hmono.trans fWE) ht.1)
theorem kA6 {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) : MemLp (aD0 lambda F) 2 (aeL T) := by
  have hc := grX hT hF lambda
  apply (memLp_two_iff_integrable_sq_norm
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
  exact (hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
theorem adZW {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → State iota} (hF : MemLp F 2 (aeL T))
    (lambda : iota → NNReal) :
    (∫ t, ‖aD0 lambda F t‖ ^ 2 ∂aeL T) ≤
      T ^ 2 * ∫ t, ‖F t‖ ^ 2 ∂aeL T := by
  let energy : ℝ := ∫ t, ‖F t‖ ^ 2 ∂aeL T
  have he : 0 ≤ energy := integral_nonneg (fun _ => sq_nonneg _)
  have hu := kA6 hT hF lambda
  calc
    _ ≤ ∫ _t, T * energy ∂aeL T := by
      apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hu.1).mp hu)
        (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (r8i hF lambda
        (Ioc_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_right ht.2 he)
    _ = _ := by
      simp [energy, aeL, integral_const, Measure.real, Real.volume_Ioc, hT,
        ENNReal.toReal_ofReal, pow_two, mul_assoc]
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set TopologicalSpace
namespace PoincareMT.c1P
variable {V H : Type*}
  [Ql V] [InnerProductSpace ℝ V] [Qx V]
  [Ql H] [InnerProductSpace ℝ H] [Qx H]
def fSb (J : V →L[ℝ] H) (u a : H) : Prop := operator J (u + a) = u
theorem r8N (J : V →L[ℝ] H) (u a : H) :
    fSb J u a ↔
      ∃ v : V, J v = u ∧ ∀ w : V, inner ℝ w v = inner ℝ (J w) (u + a) := by
  constructor
  · intro h
    exact ⟨solution J (u + a), h, kBi J (u + a)⟩
  · rintro ⟨v, hv, hpair⟩
    have heq := nzV J (u + a) v hpair
    change J (solution J (u + a)) = u
    rw [← heq, hv]
theorem o9f (J : V →L[ℝ] H) (hc : IsCompactOperator J)
    (hd : DenseRange J) (hnorm : ‖J‖ ≤ 1) (u a : H) :
    fSb J u a ↔ ∀ i : a5g J,
      (aWc J hc hd).repr a i =
        (d1F J hc hd hnorm i : ℝ) * (aWc J hc hd).repr u i := by
  constructor
  · intro h i
    have hi := congrArg (fun x : H => (aWc J hc hd).repr x i) h
    rw [nzR] at hi
    simp only [map_add, lp.coeFn_add, Pi.add_apply, nzS] at hi ⊢
    have hmu := i.1.property
    field_simp
    nlinarith [hi]
  · intro h
    apply (aWc J hc hd).repr.injective
    apply lp.ext
    funext i
    rw [nzR]
    simp only [map_add, lp.coeFn_add, Pi.add_apply, h i, nzS]
    have hmu := i.1.property
    field_simp
    <;> ring
open amv (State aeL)
end PoincareMT.c1P
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Poincare.Analysis.acI.aq7.Canonical
theorem ad4d
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    (aZT : C.elq U)
    {u : l9 n → ℝ} (hu : Qi u U)
    (hw : cg6 C u U) {z : l9 n} (hz : z ∈ U)
    {ρ : l9 n → ℝ} (hρ : Qj ℝ ∞ ρ)
    (hρc : Qf ρ) :
    ∃ χ : ContDiffBump z, tsupport χ ⊆ U ∧
      ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        (∫ y, ∑ i, (χ y * wW i (aBP u ρ r) y) ^ 2) ≤ B := by
  obtain ⟨V, C', u', hV, hzV, hVU, hC', hpc, hbc, hcc, hu', huc,
    bHP, gLH, cZv, cyu, hw'⟩ := kBt hU hC hu hw hz
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let χ : ContDiffBump z :=
    { rIn := δ / 8
      rOut := δ / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have nAh : tsupport χ ⊆ ball z (δ / 2) := by
    rw [χ.tsupport_eq]
    intro y hy
    exact (mem_closedBall.mp hy).trans_lt (by change δ / 4 < δ / 2; linarith)
  have hKV : closedBall z (δ / 2) ⊆ V := by
    intro y hy
    exact hδV ((mem_closedBall.mp hy).trans_lt (by linarith))
  have hχV : tsupport χ ⊆ V := nAh.trans (ball_subset_closedBall.trans hKV)
  obtain ⟨ε, hε, hsupport⟩ := i9R
    (isCompact_closedBall z (δ / 2)) hV hKV hρc
  obtain ⟨κ, hκ, hell⟩ := aZT
  have aCM : ∀ i j, Qj ℝ ∞ (C'.principal i j) :=
    fun i j => contDiffOn_univ.mp (hC'.1 i j)
  have bFa : ∀ i, Qj ℝ ∞ (C'.drift i) :=
    fun i => contDiffOn_univ.mp (hC'.2.1 i)
  have d1H : Qj ℝ ∞ C'.zeroth := contDiffOn_univ.mp hC'.2.2
  have nAi : ∀ y ∈ tsupport χ, ∀ ξ : Euclid n,
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, C'.principal i j y * ξ i * ξ j := by
    intro y hy ξ
    simp_rw [bHP _ _ (hχV hy)]
    exact hell y (hVU (hχV hy)) ξ
  obtain ⟨B, hB, zQ⟩ := ad4e
    aCM hpc bFa hbc d1H hcc hu' huc hw'
    hρ hρc χ.contDiff χ.hasCompactSupport hκ nAi
  refine ⟨χ, hχV.trans hVU, ε, B, hε, hB, ?_⟩
  intro r hr hrε
  have hconv : EqOn (aBP u' ρ r) (aBP u ρ r)
      (ball z (δ / 2)) := by
    intro w hwball
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ V
    · rw [cyu hy]
    · have he : aqB ρ r (w - y) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := a44 (aqB ρ r) w)
          (fun h => hy (hsupport r hr hrε w (ball_subset_closedBall hwball) h))
      simp only [he, zero_mul]
  have hderiv (i : Fin n) {y : l9 n} (hy : y ∈ tsupport χ) :
      wW i (aBP u' ρ r) y =
        wW i (aBP u ρ r) y :=
    congrArg (fun A : l9 n →L[ℝ] ℝ => A (ajA i))
      (hconv.eventuallyEq_of_mem (isOpen_ball.mem_nhds (nAh hy))).fderiv_eq
  calc
    (∫ y, ∑ i, (χ y * wW i (aBP u ρ r) y) ^ 2) =
        (∫ y, ∑ i, (χ y * wW i (aBP u' ρ r) y) ^ 2) := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ tsupport χ
      · simp_rw [hderiv _ hy]
      · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    _ ≤ B := zQ r hr
      (fun y hy => hsupport r hr hrε y (ball_subset_closedBall (nAh hy)))
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem ad32
    {n : ℕ} {U K : Set (l9 n)} (hU : IsOpen U)
    (hK : Qe K) (hKU : K ⊆ U)
    {u : l9 n → ℝ} (hu : LocallyIntegrableOn u U volume)
    {g : Fin n → l9 n → ℝ} (hg : ∀ i, MemLp (g i) 2 volume)
    (aaj : ∀ i (phi : l9 n → ℝ), Qj ℝ ∞ phi →
      Qf phi → tsupport phi ⊆ U →
      (∫ y in U, phi y * g i y) = -(∫ y in U, wW i phi y * u y))
    {ρ : l9 n → ℝ} (hρ : Qj ℝ ∞ ρ)
    (hρc : Qf ρ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (∫ y in K, ∑ i, (wW i (aBP u ρ r) y) ^ 2) ≤ B := by
  obtain ⟨ε, hε, hsupport⟩ :=
    i9R hK hU hKU hρc
  let A : ℝ := ∑ i, (∫ y, ‖ρ y‖) ^ 2 * (∫ y, (g i y) ^ 2)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun y => sq_nonneg _)))
  refine ⟨ε, A + 1, hε, by positivity, ?_⟩
  intro r hr hrε
  have jg : Qj ℝ ∞ (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qf (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have hderiv (i : Fin n) {y : l9 n} (hy : y ∈ K) :
      wW i (aBP u ρ r) y = aBP (g i) ρ r y := by
    exact i9T hU hu
      (((hg i).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      (aaj i) jg hcompact (hsupport r hr hrε y hy)
  have hsq (i : Fin n) : Integrable (fun y => (aBP (g i) ρ r y) ^ 2) volume :=
    (d1J (hg i) jg.continuous hcompact).integrable_sq
  calc
    (∫ y in K, ∑ i, (wW i (aBP u ρ r) y) ^ 2) =
        ∫ y in K, ∑ i, (aBP (g i) ρ r y) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      simp_rw [hderiv _ hy]
    _ ≤ ∫ y, ∑ i, (aBP (g i) ρ r y) ^ 2 :=
      setIntegral_le_integral (integrable_finsetSum _ (fun i _ => hsq i))
        (Eventually.of_forall (fun y => Finset.sum_nonneg (fun i _ => sq_nonneg _)))
    _ = ∑ i, ∫ y, (aBP (g i) ρ r y) ^ 2 :=
      integral_finsetSum _ (fun i _ => hsq i)
    _ ≤ A := Finset.sum_le_sum (fun i _ =>
      g3v (hg i) hρ.continuous hρc hr)
    _ ≤ A + 1 := by linarith
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter Metric
open Poincare.Analysis.Convolution
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem aOS.congr_ae
    {n k : ℕ} {U : Set (l9 n)} {u v : l9 n → ℝ}
    (hu : aOS U k u) (huv : u =ᵐ[volume.restrict U] v) :
    aOS U k v := by
  cases k with
  | zero => exact MemLp.ae_eq huv hu
  | succ k =>
    obtain ⟨hum, g, hg, aaj⟩ := hu
    refine ⟨MemLp.ae_eq huv hum, g, hg, ?_⟩
    intro i φ hφ hφc hφU
    rw [aaj i φ hφ hφc hφU]
    congr 1
    exact integral_congr_ae (huv.mono fun y hy =>
      congrArg (fun a => wW i φ y * a) hy)
def fAQ {n : ℕ} :
    (k : ℕ) → (Fin k → Fin n) → (l9 n → ℝ) → l9 n → ℝ
  | 0, _, u => u
  | k + 1, p, u => fAQ k (Fin.tail p) (wW (p 0) u)
private theorem ad4x
    {n k : ℕ} {V : Set (l9 n)} {u w : l9 n → ℝ}
    (hV : IsOpen V) (huw : EqOn u w V) :
    ∀ p : Fin k → Fin n, EqOn (fAQ k p u) (fAQ k p w) V := by
  induction k generalizing u w with
  | zero => intro p; exact huw
  | succ k ih =>
    intro p
    apply ih
    intro y hy
    exact congrArg (fun A : l9 n →L[ℝ] ℝ => A (ajA (p 0)))
      (huw.eventuallyEq_of_mem (hV.mem_nhds hy)).fderiv_eq
theorem aOS.ad4y
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) (hU : IsOpen U) :
    ∃ G : (Fin k → Fin n) → l9 n → ℝ,
      (∀ p, MemLp (G p) 2 (volume.restrict U)) ∧
      ∀ (η : l9 n → ℝ), Qj ℝ ∞ η → Qf η →
        ∀ (V : Set (l9 n)), IsOpen V →
          (∀ x ∈ V, tsupport (a44 η x) ⊆ U) →
          ∀ p : Fin k → Fin n,
            EqOn (fAQ k p (asz η u))
              (asz η (U.indicator (G p))) V := by
  induction k generalizing u with
  | zero =>
    refine ⟨fun _ => u, fun _ => hu, ?_⟩
    intro η hη hηc V hV hs p x hx
    change (∫ y, η (x-y) * u y) = ∫ y, η (x-y) * U.indicator u y
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · have hzero : η (x-y) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := a44 η x)
          (fun h => hy (hs x hx h))
      rw [hzero, zero_mul, zero_mul]
  | succ k ih =>
    obtain ⟨hum, g, hg, aaj⟩ := hu
    have hrep (i : Fin n) := ih (hg i)
    choose G hGm hGe using hrep
    refine ⟨fun p => G (p 0) (Fin.tail p), fun p => hGm (p 0) (Fin.tail p), ?_⟩
    intro η hη hηc V hV hs p
    have fO : EqOn (wW (p 0) (asz η u))
        (asz η (g (p 0))) V := by
      intro x hx
      exact i9T hU
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hum.locallyIntegrable (by norm_num)))
        (hg (p 0)).locallyIntegrableOn (aaj (p 0)) hη hηc (hs x hx)
    exact (ad4x hV fO (Fin.tail p)).trans
      (hGe (p 0) η hη hηc V hV hs (Fin.tail p))
theorem aOS.ad4z
    {n k : ℕ} {U : Set (l9 n)} {u : l9 n → ℝ}
    (hu : aOS U k u) (hU : IsOpen U)
    {z : l9 n} (hz : z ∈ U)
    {ρ : l9 n → ℝ} (hρ : Qj ℝ ∞ ρ) (hρc : Qf ρ) :
    ∃ s : ℝ, 0 < s ∧ closedBall z s ⊆ U ∧
      ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        (∫ y in ball z s, ∑ p : Fin k → Fin n,
          (fAQ k p (aBP u ρ r) y) ^ 2) ≤ B := by
  classical
  obtain ⟨G, hGm, hGe⟩ := hu.ad4y hU
  let G₀ (p : Fin k → Fin n) := U.indicator (G p)
  have hG₀ (p : Fin k → Fin n) : MemLp (G₀ p) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet).mpr (hGm p)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let s := R / 2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsU : closedBall z s ⊆ U := by
    intro y hy
    apply hRU
    exact (mem_closedBall.mp hy).trans_lt (by dsimp only [s]; linarith)
  obtain ⟨ε, hε, hsupport⟩ := i9R
    (isCompact_closedBall z s) hU hsU hρc
  let A : ℝ := ∑ p : Fin k → Fin n, (∫ y, ‖ρ y‖) ^ 2 * (∫ y, G₀ p y ^ 2)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun p _ =>
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun y => sq_nonneg _)))
  refine ⟨s, hs, hsU, ε, A + 1, hε, by positivity, ?_⟩
  intro r hr hrε
  have jg : Qj ℝ ∞ (aqB ρ r) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
  have hcompact : Qf (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  have hderiv (p : Fin k → Fin n) {y : l9 n} (hy : y ∈ ball z s) :
      fAQ k p (aBP u ρ r) y = aBP (G₀ p) ρ r y :=
    hGe (aqB ρ r) jg hcompact (ball z s) isOpen_ball
      (fun x hx => hsupport r hr hrε x (ball_subset_closedBall hx)) p hy
  have hsq (p : Fin k → Fin n) : Integrable (fun y => aBP (G₀ p) ρ r y ^ 2) :=
    (d1J (hG₀ p) jg.continuous hcompact).integrable_sq
  calc
    (∫ y in ball z s, ∑ p : Fin k → Fin n,
        (fAQ k p (aBP u ρ r) y) ^ 2) =
        ∫ y in ball z s, ∑ p : Fin k → Fin n, aBP (G₀ p) ρ r y ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simp_rw [hderiv _ hy]
    _ ≤ ∫ y, ∑ p : Fin k → Fin n, aBP (G₀ p) ρ r y ^ 2 :=
      setIntegral_le_integral (integrable_finsetSum _ (fun p _ => hsq p))
        (Eventually.of_forall (fun y => Finset.sum_nonneg (fun p _ => sq_nonneg _)))
    _ = ∑ p : Fin k → Fin n, ∫ y, aBP (G₀ p) ρ r y ^ 2 :=
      integral_finsetSum _ (fun p _ => hsq p)
    _ ≤ A := Finset.sum_le_sum (fun p _ =>
      g3v (hG₀ p) hρ.continuous hρc hr)
    _ ≤ A + 1 := by linarith
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem kC8 {F : Type*} [Ql F]
    {a : E → F} (ha : Ja a) (hc : Qf a) :
    ∃ C ≥ 0, ∀ x, ‖a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ha
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩
omit [NeZero d] in
private theorem jbE {μ : Measure E} {a f : E → ℝ}
    (ha : Ja a) (hc : Qf a) (hf : MemLp f 2 μ) :
    MemLp (fun x => a x * f x) 2 μ := by
  obtain ⟨C, _, hC⟩ := kC8 ha hc
  apply hf.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hf.1)
  exact Eventually.of_forall fun x => by
    simpa only [Pi.mul_apply, norm_mul] using
      mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (f x))
omit [NeZero d] in
private theorem nFO {a : E → ℝ} (ha : Ja a)
    (hc : Qf a) {V O : Set E} (hV : MeasurableSet V)
    (hs : tsupport a ⊆ V) {f : ℕ → E → ℝ}
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => a x * f n x) 2 (volume.restrict O))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := kC8 ha hc
  have hb (n : ℕ) : eLpNorm (fun x => a x * f n x) 2 (volume.restrict O) ≤
      ENNReal.ofReal C * eLpNorm (f n) 2 (volume.restrict V) := by
    have heq : (fun x => a x * f n x) = V.indicator (fun x => a x * f n x) := by
      funext x
      by_cases hx : x ∈ V
      · simp [hx]
      · have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
        simp [hx, ha0]
    calc
      _ ≤ eLpNorm (fun x => a x * f n x) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (V.indicator (fun x => a x * f n x)) 2 volume :=
        congrArg (fun f : E → ℝ => eLpNorm f 2 volume) heq
      _ = eLpNorm (fun x => a x * f n x) 2 (volume.restrict V) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hV
      _ ≤ _ := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
        exact Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.ofReal_ne_top))
    (fun _ => bot_le) hb
private theorem nFP (f : E → ℝ) (k : Fin d) (hk : k ≠ 0)
    (h : ℝ) {x : E} (hx : x ∈ acT d) :
    oI k h ((acT d).indicator f) x = oI k h f x := by
  have hx' : x + h • EuclideanSpace.single k 1 ∈ acT d := by
    simpa [acT, PiLp.add_apply, PiLp.smul_apply, hk.symm] using hx
  simp [oI, hx, hx']
omit [NeZero d] in
private theorem nFQ {f : E → ℝ} (hf : MemLp f 2 volume)
    (k : Fin d) (h : ℝ) : MemLp (oI k h f) 2 volume := by
  by_cases hh : h = 0
  · simp only [hh, dkv]
    exact MemLp.zero
  · rw [kNw k hh]
    simpa only [div_eq_mul_inv, Pi.sub_apply] using
      ((d3X k h hf).sub hf).mul_const h⁻¹
private theorem aewK {u g : E → ℝ}
    (hu : MemLp ((acT d).indicator u) 2 volume)
    (hg : MemLp ((acT d).indicator g) 2 volume)
    (i k : Fin d) (hk : k ≠ 0) (h : ℝ)
    (hw : aaK i ((acT d).indicator g)
      ((acT d).indicator u) univ) :
    aaK i (oI k h ((acT d).indicator g))
      (oI k h u) (acT d) := by
  have ht := (gnx.jiG k i h
    (by simpa using hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (by simpa using hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hw).restrict
      ayw (subset_univ _)
  intro φ hφ hc hs
  calc
    _ = ∫ x in acT d,
        oI k h ((acT d).indicator u) x *
          fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
      rw [nFP u k hk h hx]
    _ = _ := ht φ hφ hc hs
theorem sfD
    {u χ : E → ℝ} (hu0 : aLR 2 u (acT d))
    (hu2 : ac4 2 2 u (acT d))
    (hχ : Qj ℝ (⊤ : ℕ∞) χ) (hc : Qf χ)
    (k : Fin d) (hk : k ≠ 0) :
    aLR 2 (fun x => χ x * afg 2 k u (acT d) x)
      (acT d) := by
  classical
  let H := acT d
  let p (i : Fin d) := afg 2 i u H
  let q (i : Fin d) := afg 2 k (p i) H
  have hp (i : Fin d) : MemLp (p i) 2 (volume.restrict H) :=
    aXW hu2.aDZ i
  have hpi (i : Fin d) : awB 2 (p i) H := (hu2.bO8 i).aDZ
  have hq (i : Fin d) : MemLp (q i) 2 (volume.restrict H) :=
    aXW (hpi i) k
  have hwp (i : Fin d) : aaK i (p i) u H :=
    aMo hu2.aDZ i
  have hwq (i : Fin d) : aaK k (q i) (p i) H :=
    aMo (hpi i) k
  let U := H.indicator u
  let P (i : Fin d) := H.indicator (p i)
  let Q (i : Fin d) := H.indicator (q i)
  have hU : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu2.memLp
  have hP (i : Fin d) : MemLp (P i) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hp i)
  have hQ (i : Fin d) : MemLp (Q i) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr (hq i)
  let wu : aLN (ENNReal.ofReal (2 : ℝ)) u H :=
    { memLp := by simpa using hu2.memLp
      ak8 := fun x => WithLp.toLp 2 (fun i => p i x)
      aJC := fun i => by simpa using hp i
      aWg := hwp }
  have hzero (i : Fin d) : aaK i (P i) U univ := by
    have hz := (eIX (p := 2) ayw (by norm_num)
      (by simpa using hu0) wu).aWg i
    simpa [eIX, wu, P, U, H, PiLp.toLp_apply] using hz
  have dIO (i : Fin d) : aaK k (Q i) (P i) univ :=
    aewJ k hk (hp i) (hq i) (hwq i)
  let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hstep : Tendsto step atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      change 1 / ((n : ℝ) + 1) ≠ 0
      positivity
  obtain ⟨R, _, hsR⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 (0 : E)
  let V : Set E := Metric.ball 0 (R + 1)
  have hV : IsOpen V := Metric.isOpen_ball
  have hVc : Qe (closure V) :=
    (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hsV : tsupport χ ⊆ V := hsR.trans (Metric.closedBall_subset_ball (by linarith))
  let D (i : Fin d) (x : E) := fderiv ℝ χ x (EuclideanSpace.single i 1)
  have hD (i : Fin d) : Ja (D i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc (i : Fin d) : Qf (D i) := hc.fderiv_apply ℝ _
  have hDs (i : Fin d) : tsupport (D i) ⊆ V :=
    (tsupport_fderiv_apply_subset ℝ _).trans hsV
  obtain ⟨C₀, hC₀, hCχ⟩ := kC8 hχ.continuous hc
  obtain ⟨C₁, hC₁, kC5⟩ := kC8 (hχ.continuous_fderiv (by simp)) (hc.fderiv ℝ)
  let wdq (h : ℝ) : aLN 2 (oI k h u) H :=
    { memLp := (kC6 hu0 k hk h).1.1
      ak8 := fun x => WithLp.toLp 2 (fun i => oI k h (P i) x)
      aJC := fun i => (nFQ (hP i) k h).restrict H
      aWg := fun i => aewK hU (hP i) i k hk h (hzero i) }
  let cNE (n : ℕ) : aLN 2 (fun x => χ x * oI k (step n) u x) H :=
    (wdq (step n)).dmD (by norm_num) ayw hχ hC₀ hC₁
      (by simpa only [Real.norm_eq_abs] using hCχ) kC5
  have hseq (n : ℕ) : aLR 2 (fun x => χ x * oI k (step n) u x) H :=
    fGP ayw (kC6 hu0 k hk (step n)) hχ hc
  have sfI : Tendsto (fun n => eLpNorm
      (fun x => oI k (step n) U x - P k x) 2 (volume.restrict V)) atTop (𝓝 0) :=
    (nFR.sfJ hU (hP k) k
      (hzero k) hV hVc).comp hstep
  have aewL (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => oI k (step n) (P i) x - Q i x) 2 (volume.restrict V)) atTop (𝓝 0) :=
    (nFR.sfJ (hP i) (hQ i) k
      (dIO i) hV hVc).comp hstep
  let target : E → ℝ := fun x => χ x * p k x
  let G (i : Fin d) (x : E) := χ x * Q i x + D i x * P k x
  have htarget : MemLp target 2 (volume.restrict H) := jbE hχ.continuous hc (hp k)
  have hG (i : Fin d) : MemLp (G i) 2 (volume.restrict H) :=
    ((jbE hχ.continuous hc (hQ i)).add
      (jbE (hD i) (hDc i) (hP k))).restrict H
  have hv : Tendsto (fun n => eLpNorm
      (fun x => χ x * oI k (step n) u x - target x) 2 (volume.restrict H))
      atTop (𝓝 0) := by
    have hl := nFO (O := H) hχ.continuous hc hV.measurableSet hsV sfI
    apply hl.congr'
    refine Eventually.of_forall fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
    change χ x * (oI k (step n) U x - P k x) =
      χ x * oI k (step n) u x - χ x * p k x
    rw [nFP u k hk (step n) hx, show P k x = p k x from
      Set.indicator_of_mem hx _]
    ring
  have hd (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => (cNE n).ak8 x i - G i x) 2 (volume.restrict H)) atTop (𝓝 0) := by
    have hl1 := nFO (O := H) hχ.continuous hc hV.measurableSet hsV (aewL i)
    have hl2 := nFO (O := H) (hD i) (hDc i) hV.measurableSet (hDs i) sfI
    have hb (n : ℕ) : eLpNorm (fun x => (cNE n).ak8 x i - G i x) 2
        (volume.restrict H) ≤
        eLpNorm (fun x => χ x * (oI k (step n) (P i) x - Q i x)) 2 (volume.restrict H) +
        eLpNorm (fun x => D i x * (oI k (step n) U x - P k x)) 2 (volume.restrict H) := by
      have heq : (fun x => (cNE n).ak8 x i - G i x) =ᵐ[volume.restrict H]
          (fun x => χ x * (oI k (step n) (P i) x - Q i x) +
            D i x * (oI k (step n) U x - P k x)) := by
        filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
        simp only [cNE, wdq, aLN.dmD, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, G, D]
        rw [nFP u k hk (step n) hx]
        ring
      rw [eLpNorm_congr_ae heq]
      apply eLpNorm_add_le _ _ (by norm_num)
      · exact (jbE hχ.continuous hc
          ((nFQ (hP i) k (step n)).sub (hQ i))).1.restrict
      · exact (jbE (hD i) (hDc i)
          ((nFQ hU k (step n)).sub (hP k))).1.restrict
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hl1.add hl2) (fun _ => bot_le) hb
  have hwG (i : Fin d) : aaK i (G i) target H := by
    apply aaK.nD3 (p := 2) ayw (by norm_num)
      (by simpa using htarget) (by simpa using hG i)
      (ψ := fun n x => χ x * oI k (step n) u x)
      (gψ := fun n x => (cNE n).ak8 x i)
    · exact fun n => (cNE n).aWg i
    · intro n
      convert! (cNE n).memLp.sub htarget using 1
      norm_num
    · simpa using hv
    · intro n
      convert! ((cNE n).aJC i).sub (hG i) using 1
      norm_num
    · simpa using hd i
  let w : aLN 2 target H :=
    { memLp := htarget
      ak8 := fun x => WithLp.toLp 2 (fun i => G i x)
      aJC := hG
      aWg := hwG }
  exact aLR.ozS ayw hseq cNE w hv hd
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Poincare.Analysis.Sobolev.dyO
open Weak aPG Poincare.Analysis.Sobolev.Euclidean
open cYz
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem nDX (s : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hreg : d1R.IsRegular (d : ℝ) p (s + 1))
    (hdp : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p)
    {u : E → ℝ} (hc : Qf u)
    (hu : ac4 (1 + s) (ENNReal.ofReal p) u (acT d)) :
    ∃ q : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧ ac4 1 (ENNReal.ofReal q) u (acT d) := by
  induction s generalizing p u with
  | zero => exact ⟨p, hp, by simpa using hdp, by simpa using hu⟩
  | succ s ih =>
    have hp_ne : p ≠ (d : ℝ) := hreg.nC5 (by omega)
    rcases lt_or_gt_of_ne hp_ne with dao | gAU
    · have hu' : ac4 ((s + 1) + 1) (ENNReal.ofReal p) u (acT d) := by
        simpa only [Nat.add_comm 1] using hu
      have hv := k8B (s + 1) hp dao hc hu'
      have hq : 1 ≤ (d : ℝ) * p / ((d : ℝ) - p) := by
        simpa only [dAw.cZZ] using dAw.kCt hp dao
      have le0 : d1R.IsRegular (d : ℝ)
          ((d : ℝ) * p / ((d : ℝ) - p)) (s + 1) := hreg.nC6 hp dao
      have hdpq : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * ((d : ℝ) * p / ((d : ℝ) - p)) :=
        kCv.nC4 d (s + 1) p (by linarith) dao
          (by simpa only [Nat.cast_add, Nat.cast_one] using hdp)
      exact ih hq le0 hdpq hc (by simpa only [Nat.add_comm 1, acT] using hv)
    · exact ⟨p, hp, gAU, ac4.le_of_le (by omega) hu⟩
theorem aew9 {u : E → ℝ} (hc : Qf u)
    (hu : ac4 (d + 1) 2 u {x : E | 0 < x 0}) :
    ∃ p : ℝ, 1 ≤ p ∧ (d : ℝ) < p ∧
      awB (ENNReal.ofReal p) u {x : E | 0 < x 0} := by
  have hdp2 : (d : ℝ) < ((d + 1 : ℕ) : ℝ) * 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨p, hp, hp2, hdp, hreg⟩ := d1R.nC9
    (d : ℝ) (d + 1) (by omega) (by norm_num : (1 : ℝ) < 2) hdp2
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hpe2 : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hp2.le
  have hup : ac4 (d + 1) (ENNReal.ofReal p) u (acT d) :=
    gus.h7A (d + 1)
      ayw (isClosed_tsupport u) hc.measure_lt_top.ne hpe hpe2 (subset_refl _) hu
  obtain ⟨q, hq, hdq, huq⟩ := nDX d hp hreg hdp hc
    (by simpa only [Nat.add_comm 1] using hup)
  exact ⟨q, hq, hdq, huq.aDZ⟩
end Poincare.Analysis.Sobolev.dyO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Poincare.GromovHausdorff
universe u
namespace Poincare.Alexandrov
theorem nNl
    {X Z : ℕ → axe.{u}}
    {V Y : axe.{u}} [ProperSpace V.carrier] [ProperSpace Y.carrier]
    {A : ℕ → aIy.{u}}
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (S₀ : beS (fun j => (A j).toaxe)
      (asB V L₀ hL₀).toaxe)
    (e : ∀ j, (A j).carrier → (X j).carrier) (he : ∀ j, Isometry (e j))
    (v : ∀ j, (A j).carrier) (v₀ : (asB V L₀ hL₀).carrier)
    (hv : S₀.bj2 v v₀) (bEB : ∀ j, e j (v j) = (X j).base)
    {L : ℝ} (hL : 0 < L) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB (Z j) (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB (Z j) (L + δ j) (hpos j)).carrier)
    (u₀ : (asB Y L hL).carrier) (hu : S.bj2 u u₀)
    (hX : ∀ j, bsn (X j).carrier)
    (ow : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0))
    (F : ∀ j, (X j).carrier → (Z j).carrier)
    (djD : ∀ j, F j (X j).base = (u j).val)
    (jg : ∀ j (x y : (X j).carrier),
      dist x y = t j * dist (F j x) (F j y))
    {k : ℕ} {θ c ε : ℝ} (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ)) (hε : 0 < ε)
    (hold : bEv θ v₀.val k)
    (y : ∀ j, (X j).carrier)
    (hy0 : Tendsto (fun j => dist (X j).base (y j)) atTop (𝓝 0))
    (dMk : ∀ᶠ j in atTop, ε * t j ≤ dist (X j).base (y j))
    (bZA : ∀ᶠ j in atTop,
      ¬ (∀ s : ℝ, 0 < s → ∃ z : (X j).carrier,
        dist (y j) z < s ∧
          c * dist (y j) z < dist (X j).base z - dist (X j).base (y j))) :
    bEv θ u₀.val (k + 1) := by
  classical
  let B₀ : aIy.{u} := asB V L₀ hL₀
  have sAi : dist V.base v₀.val < L₀ := by
    have h := v₀.property
    change dist v₀.val V.base < L₀ at h
    simpa only [dist_comm] using h
  obtain ⟨r, hr, eHC, w, hw, sAj⟩ := hold (L₀ - dist V.base v₀.val)
    (sub_pos.mpr sAi)
  have sAk (i : Fin k) : w i ∈ Metric.ball V.base L₀ := by
    change dist (w i) V.base < L₀
    rw [dist_comm]
    calc
      dist V.base (w i) ≤ dist V.base v₀.val + dist v₀.val (w i) :=
        dist_triangle _ _ _
      _ = dist V.base v₀.val + r := by rw [hw]
      _ < L₀ := by linarith
  let w₀ : Fin k → B₀.carrier := fun i => ⟨w i, sAk i⟩
  have hcompact : Qe (Metric.closedBall B₀.base (L₀ / 2)) := by
    apply Subtype.isCompact_iff.mpr
    have heq : Subtype.val '' Metric.closedBall B₀.base (L₀ / 2) =
        Metric.closedBall V.base (L₀ / 2) := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hz
        have hzL : z ∈ Metric.ball V.base L₀ := by
          change dist z V.base < L₀
          exact (show dist z V.base ≤ L₀ / 2 from hz).trans_lt (half_lt_self hL₀)
        exact ⟨⟨z, hzL⟩, hz, rfl⟩
    rw [heq]
    exact isCompact_closedBall V.base (L₀ / 2)
  obtain ⟨f, hf, _⟩ := e8I
    S₀ (ρ := 0) (σ := L₀ / 2) (half_pos hL₀) hcompact
    (fun j => (A j).base) (fun j => by simp)
  let q : ∀ j, Fin k → (X j).carrier := fun j i => e j (f j (w₀ i))
  have hqb (i : Fin k) :
      Tendsto (fun j => dist (X j).base (q j i)) atTop (𝓝 r) := by
    have hsource : (fun j => dist (X j).base (q j i)) =
        (fun j => dist (v j) (f j (w₀ i))) := by
      funext j
      change dist (X j).base (e j (f j (w₀ i))) = dist (v j) (f j (w₀ i))
      rw [← bEB j]
      exact (he j).dist_eq _ _
    rw [hsource, ← (show dist v₀ (w₀ i) = r from hw i)]
    exact S₀.dMl hv (hf (w₀ i))
  have hqd (i l : Fin k) : Tendsto (fun j => dist (q j i) (q j l)) atTop
      (𝓝 (dist (w i) (w l))) := by
    have hsource : (fun j => dist (q j i) (q j l)) =
        (fun j => dist (f j (w₀ i)) (f j (w₀ l))) := by
      funext j
      exact (he j).dist_eq _ _
    rw [hsource]
    exact S₀.dMl (hf (w₀ i)) (hf (w₀ l))
  apply sAl hL δ hδ hpos S u u₀ hu
    hX ow t ht ht0 F djD jg q (fun _ => r) (fun i l => dist (w i) (w l))
    (fun _ => hr) hqb hqd hθ bN7 hc hcθ hε ?_ y hy0 dMk bZA
  intro i l hil
  simpa only [hw i, hw l] using sAj i l hil
theorem bEv.stD
    {Y : Type*} [Qw Y] {θ : ℝ} {p : Y} {k N : ℕ}
    (h : bEv θ p (k + 1))
    (azd : bdk Y θ N) :
    k < cX4 θ p := by
  exact Nat.lt_of_succ_le ((gkT azd p).2.2 (k + 1) |>.mp h)
end Poincare.Alexandrov
end
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem cHC.uec
    {f : ℝ → ℝ} {a b K : ℝ}
    (hf : Qi f (Icc a b))
    (yI : ∀ x ∈ Ioo a b, czQ f (K * f x) x) :
    ∀ x ∈ Icc a b, f x ≤ Real.exp (K * (x - a)) * f a := by
  have hall := cHC.oun hf
    (continuousOn_const.mul hf) yI
  have mK := le_gronwallBound_of_liminf_deriv_right_le
    (δ := f a) (K := K) (ε := 0) (f' := fun x => K * f x) hf
    (fun x hx R hR => by
      simpa only [slope_def_field, div_eq_mul_inv, mul_comm] using
        cHC.oum (hall x hx) hR)
    le_rfl (fun _ _ => le_add_of_nonneg_right le_rfl)
  intro x hx
  simpa only [gronwallBound_ε0, mul_comm] using mK x hx
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
def dmZ {I : Type*}
    (face : I → auq d6) (V : Set d6) :
    Sum I Unit → Set d6 :=
  Sum.elim (fun i => (face i).carrier) (fun _ => closure V)
theorem oGb
    {I : Type*} [Finite I] (face : I → auq d6)
    (C : I → Qn d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (afW : frontier U = frontier V)
    (hclosure : closure U ∪ closure V = univ)
    (wD : (⋃ i, (face i).carrier) = closure U) :
    (∀ a, IsClosed (dmZ face V a)) ∧
      (∀ a, closure (interior (dmZ face V a)) =
        dmZ face V a) ∧
      Pairwise (fun a d => Disjoint
        (interior (dmZ face V a))
        (interior (dmZ face V d))) ∧
      (⋃ a, dmZ face V a) = univ ∧
      (⋃ a, frontier (dmZ face V a)) =
        ⋃ i, frontier (face i).carrier := by
  let A := dmZ face V
  have fLH (i : I) : (face i).carrier ⊆ closure U := by
    rw [← wD]
    exact subset_iUnion (fun j => (face j).carrier) i
  have iao : Disjoint (closure U) (interior (closure V)) :=
    ((hdisj.closure_right hU).mono_right interior_subset).closure_left isOpen_interior
  have uKs : Disjoint (interior (closure U)) (closure V) :=
    ((hdisj.closure_left hV).mono_left interior_subset).closure_right isOpen_interior
  have hclosed (a : Sum I Unit) : IsClosed (A a) := by
    cases a with
    | inl i => exact (face i).aoL
    | inr u => exact isClosed_closure
  have l7 (a : Sum I Unit) : closure (interior (A a)) = A a := by
    cases a with
    | inl i =>
      change closure (interior (face i).carrier) = (face i).carrier
      rw [o7]
      exact ckN (C i) (b i) (hsource i)
    | inr u =>
      change closure (interior (closure V)) = closure V
      exact subset_antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono hV.subset_interior_closure)
  have hdisjoint : Pairwise (fun a d => Disjoint (interior (A a)) (interior (A d))) := by
    intro a d had
    cases a with
    | inl i =>
      cases d with
      | inl j =>
        exact (face i).jxF (face j)
          (cW i j (fun hij => had (congrArg Sum.inl hij)))
      | inr u => exact iao.mono_left (interior_subset.trans (fLH i))
    | inr u =>
      cases d with
      | inl j => exact iao.symm.mono_right (interior_subset.trans (fLH j))
      | inr v => exact (had (by cases u; cases v; rfl)).elim
  have hcover : (⋃ a, A a) = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (show p ∈ closure U ∪ closure V from hclosure.symm ▸ mem_univ p) with hp | hp
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (wD.symm ▸ hp)
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · exact mem_iUnion.mpr ⟨Sum.inr (), hp⟩
  refine ⟨hclosed, l7, hdisjoint, hcover, ?_⟩
  apply subset_antisymm
  · intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    cases a with
    | inl i => exact mem_iUnion.mpr ⟨i, ha⟩
    | inr u =>
      change p ∈ frontier (closure V) at ha
      have hpV : p ∈ closure V := isClosed_closure.frontier_subset ha
      have hpU : p ∈ frontier U := afW.symm ▸ frontier_closure_subset ha
      obtain ⟨i, hi⟩ := mem_iUnion.mp (wD.symm ▸ hpU.1)
      refine mem_iUnion.mpr ⟨i, subset_closure hi, ?_⟩
      intro hint
      exact disjoint_left.mp uKs (interior_mono (fLH i) hint) hpV
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
theorem uJM
    {I : Type*} [Finite I] (face : I → auq d6)
    (C : I → Qn d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = C i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {C i (b i v)})
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (afW : frontier U = frontier V)
    (hclosure : closure U ∪ closure V = univ)
    (wD : (⋃ i, (face i).carrier) = closure U) :
    ∃ adjacent : aSA face → (Sum I Unit) × (Sum I Unit),
      (∀ e, (adjacent e).1 ≠ (adjacent e).2) ∧
      ∀ e a, (btd face e).map (1 / 2 : ℝ) ∈
        dmZ face V a ↔
          a = (adjacent e).1 ∨ a = (adjacent e).2 := by
  classical
  let A := dmZ face V
  let K := ⋃ e, (btd face e).map '' Icc (0 : ℝ) 1
  let _ := Fintype.ofFinite (Sum I Unit)
  obtain ⟨hclosed, l7, hdisjoint, hcover, uKt⟩ :=
    oGb face C b hsource o7 cW hU hV hdisj
      afW hclosure wD
  have hinj (i : I) (k : Fin 3) : InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) := by
    have hne : b i (k.succAbove 1) - b i (k.succAbove 0) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have h := Fin.succAbove_right_injective (p := k) ((b i).ind.injective heq)
      norm_num at h
    have acW {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
        adz (b i (k.succAbove 0)) (b i (k.succAbove 1)) t ∈ (C i).source :=
      hsource i (Euler.fe1 (b i) k
        (Euler.b9v _ _ ▸ mem_image_of_mem _ ht))
    intro t ht s hs heq
    rw [fq] at heq
    exact smul_left_injective ℝ hne (add_left_cancel ((C i).injOn (acW ht) (acW hs) heq))
  have nZ (e d : aSA face) (hed : e ≠ d) :
      (btd face e).map '' Icc (0 : ℝ) 1 ∩
        (btd face d).map '' Icc (0 : ℝ) 1 ⊆
      {(btd face e).map 0, (btd face e).map 1} := by
    apply Euler.iaj face C b hsource fq hinj hinter
      e.out.1 d.out.1 e.out.2 d.out.2
    intro heq
    apply hed
    have h := (dkW face e.out.1 d.out.1 e.out.2 d.out.2).mpr heq
    exact (Quotient.out_eq e).symm.trans (h.trans (Quotient.out_eq d))
  have hK : K = ⋃ a, frontier (A a) := by
    rw [uKt]
    apply subset_antisymm
    · intro p hp
      obtain ⟨e, he⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨e.out.1, (face e.out.1).aPE e.out.2 he⟩
    · intro p hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      rw [(face i).bLg] at hi
      obtain ⟨k, hk⟩ := mem_iUnion.mp hi
      apply mem_iUnion.mpr
      refine ⟨au9 face i k, ?_⟩
      rw [jw3]
      exact hk
  have hdense : Dense Kᶜ := by
    rw [hK]
    simpa only [Finset.mem_univ, iUnion_true] using
      Poincare.Topology.lff Finset.univ A
        (fun a _ => hclosed a)
  have eJ2 (e : aSA face) : ∃ a d : Sum I Unit, a ≠ d ∧
      ∀ f, (btd face e).map (1 / 2 : ℝ) ∈ A f ↔ f = a ∨ f = d := by
    let q := (btd face e).map (1 / 2 : ℝ)
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have fLI : (btd face e).map '' Icc (0 : ℝ) 1 ⊆
        frontier (face e.out.1).carrier :=
      (face e.out.1).aPE e.out.2
    have lfh : (btd face e).map '' Icc (0 : ℝ) 1 ⊆
        (chartAt d6 (face e.out.1).chart).source :=
      fLI.trans ((face e.out.1).aoL.frontier_subset.trans
        (face e.out.1).cGO)
    have aCe : q ∈ frontier (face e.out.1).carrier :=
      fLI ⟨1 / 2, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    obtain ⟨W, L, R, hW, hqW, _, _, _, hL, hR, _, asY, oGn⟩ :=
      lfi
        (btd face) e (face e.out.1).chart (hinj e.out.1 e.out.2)
        lfh (fun d hde => nZ e d hde.symm) ht (s := univ) Filter.univ_mem
    have fLJ : W ⊆ closure (L ∪ R) := by
      rw [← asY]
      intro z hz
      apply mem_closure_iff.mpr
      intro O hO hzO
      obtain ⟨w, ⟨hwO, hwW⟩, hwK⟩ :=
        hdense.inter_open_nonempty (O ∩ W) (hO.inter hW) ⟨z, hzO, hz⟩
      exact ⟨w, hwO, hwW, hwK⟩
    have hlocal (a : Sum I Unit) : W ∩ frontier (A a) ⊆ K := by
      intro z hz
      rw [hK]
      exact mem_iUnion.mpr ⟨a, hz.2⟩
    obtain ⟨a, d, had, _, _, cHN⟩ :=
      Poincare.Topology.lfj
        A hclosed l7 hdisjoint hcover (hW.mem_nhds hqW) asY
        hL.isConnected.isPreconnected hR.isConnected.isPreconnected hL.nonempty hR.nonempty
        oGn.1 oGn.2 fLJ hlocal ⟨Sum.inl e.out.1, aCe⟩
    exact ⟨a, d, had, cHN⟩
  choose left right aDj aJE using eJ2
  exact ⟨fun e => (left e, right e), aDj, aJE⟩
theorem uJN
    {I : Type*} (face : I → auq d6)
    (C : I → Qn d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (C i).source)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (afW : frontier U = frontier V)
    (wD : (⋃ i, (face i).carrier) = closure U) (aNL : IsPreconnected V) :
    ∀ a, IsPreconnected (interior (dmZ face V a)) ∧
      Disjoint (interior (dmZ face V a))
        (⋃ e : aSA face, (btd face e).map '' Icc (0 : ℝ) 1) := by
  let A := dmZ face V
  have fLH (i : I) : (face i).carrier ⊆ closure U := by
    rw [← wD]
    exact subset_iUnion (fun j => (face j).carrier) i
  have iao : Disjoint (closure U) (interior (closure V)) :=
    ((hdisj.closure_right hU).mono_right interior_subset).closure_left isOpen_interior
  have csq : interior (closure V) = V := by
    apply subset_antisymm ?_ hV.subset_interior_closure
    intro p hp
    by_contra hpV
    have hpf : p ∈ frontier V :=
      ⟨interior_subset hp, by simpa only [hV.interior_eq] using hpV⟩
    have hpU : p ∈ closure U := (afW.symm ▸ hpf).1
    exact disjoint_left.mp iao hpU hp
  have hconn (a : Sum I Unit) : IsPreconnected (interior (A a)) := by
    cases a with
    | inl i =>
      change IsPreconnected (interior (face i).carrier)
      rw [o7, gpp (C i) (hsource i)]
      exact (convex_convexHull ℝ (range (b i))).interior.isPreconnected.image (C i)
        ((C i).continuousOn.mono (interior_subset.trans (hsource i)))
    | inr u =>
      change IsPreconnected (interior (closure V))
      rwa [csq]
  have kO (a : Sum I Unit) :
      Disjoint (interior (A a)) (⋃ i, frontier (face i).carrier) := by
    apply disjoint_left.mpr
    intro p hp hf
    obtain ⟨i, hi⟩ := mem_iUnion.mp hf
    cases a with
    | inl j =>
      by_cases hji : j = i
      · subst j
        exact hi.2 hp
      · exact (cW j i hji ⟨interior_subset hp,
          (face i).aoL.frontier_subset hi⟩).2 hp
    | inr u =>
      exact disjoint_left.mp iao
        (fLH i ((face i).aoL.frontier_subset hi)) hp
  intro a
  refine ⟨hconn a, (kO a).mono_right ?_⟩
  intro p hp
  obtain ⟨e, he⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨e.out.1, (face e.out.1).aPE e.out.2 he⟩
end PoincareMT
end
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (fI5)
end PoincareMT.Proofs.M03
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff
namespace PoincareMT.amO
theorem tVu (h : 𝓢(ℂ, ℂ))
    (hs : Qf (h : ℂ → ℂ)) :
    av2 h = bLw h := by
  have hC : Qj ℝ 1 (av2 h) :=
    k28 (h.smooth 1) hs
  have hP : Qj ℝ 1 (bLw h) :=
    (ong h).of_le (by simp)
  have hbar (z : ℂ) : ahO (bLw h) z = h z := by
    simpa only [ahO, bfo, smul_apply, add_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      k3b h z
  have cZE : Differentiable ℂ (fun z => av2 h z - bLw h z) := by
    intro z
    have hCd := hC.differentiable one_ne_zero z
    have hPd := hP.differentiable one_ne_zero z
    apply jrM (hCd.sub hPd)
    change bfo (fderiv ℝ
      (fun w => av2 h w - bLw h w) z) = 0
    rw [fderiv_fun_sub hCd hPd, map_sub]
    change ahO (av2 h) z - ahO (bLw h) z = 0
    rw [om2 (h.smooth 1) hs, hbar, sub_self]
  obtain ⟨R, _, hRs⟩ := hs.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  have bWl : Tendsto (av2 h) (cocompact ℂ) (𝓝 0) :=
    tVr h.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans (hRs.trans ball_subset_closedBall))
      (fun z => h.norm_le_seminorm ℝ z)
  have hzero : Tendsto (fun z => av2 h z - bLw h z)
      (cocompact ℂ) (𝓝 0) := by
    simpa only [sub_self] using bWl.sub (onh h)
  funext z
  exact sub_eq_zero.mp (cZE.apply_eq_of_tendsto_cocompact z hzero)
theorem onf (h : 𝓢(ℂ, ℂ))
    (hs : Qf (h : ℂ → ℂ)) :
    (fun z => fderiv ℝ (av2 h) z 1) =ᵐ[volume]
      (fun z => h z + bkn (h.toLp 2 volume) z) ∧
    (fun z => fderiv ℝ (av2 h) z I) =ᵐ[volume]
      (fun z => I * (bkn (h.toLp 2 volume) z - h z)) := by
  rw [tVu h hs]
  have hboth : ∀ᵐ z ∂volume,
      fderiv ℝ (bLw h) z 1 = h z + bkn (h.toLp 2 volume) z ∧
      fderiv ℝ (bLw h) z I =
        I * (bkn (h.toLp 2 volume) z - h z) := by
    filter_upwards [tVv h] with z hz
    have hbar := k3b h z
    have hx : fderiv ℝ (bLw h) z 1 =
        h z + bkn (h.toLp 2 volume) z := by
      calc
        _ = (fderiv ℝ (bLw h) z 1 +
            I * fderiv ℝ (bLw h) z I) / 2 +
          (fderiv ℝ (bLw h) z 1 -
            I * fderiv ℝ (bLw h) z I) / 2 := by ring
        _ = _ := by rw [hbar, hz]
    refine ⟨hx, ?_⟩
    calc
      _ = I * ((fderiv ℝ (bLw h) z 1 -
          I * fderiv ℝ (bLw h) z I) / 2 -
        (fderiv ℝ (bLw h) z 1 +
          I * fderiv ℝ (bLw h) z I) / 2) := by
        linear_combination (fderiv ℝ (bLw h) z I) * I_mul_I
      _ = _ := by rw [hbar, hz]
  exact ⟨hboth.mono fun _ h => h.1, hboth.mono fun _ h => h.2⟩
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Ql E] [Qu ℂ E]
private theorem om1 {P : E →L[ℂ] E} (hP : IsUnit P) :
    Function.Injective P := by
  intro v w h
  have hh := congrArg (fun y => Ring.inverse P y) h
  change (Ring.inverse P * P) v = (Ring.inverse P * P) w at hh
  rw [Ring.inverse_mul_cancel _ hP] at hh
  exact hh
variable [Qx E]
theorem tVa
    {A P : ℂ → E →L[ℂ] E} {F : ℂ → E} {s : Set ℂ}
    (hs : IsOpen s) (hP : Qj ℝ 1 P) (hunit : ∀ z, IsUnit (P z))
    (aQg : ∀ z, ahO P z = A z * P z)
    (hF : Qq ℝ 1 F s) (hFeq : ∀ z ∈ s, ahO F z = A z (F z)) :
    DifferentiableOn ℂ (fun z => Ring.inverse (P z) (F z)) s := by
  let H := fun z => Ring.inverse (P z) (F z)
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hPH : (fun z => P z (H z)) = F := by
    funext z
    change (P z * Ring.inverse (P z)) (F z) = F z
    rw [Ring.mul_inverse_cancel _ (hunit z)]
    rfl
  intro z hz
  have hInv : Qo ℝ 1 (fun w => Ring.inverse (P w)) z := by
    obtain ⟨u, hu⟩ := hunit z
    have hi : Qo ℝ 1 Ring.inverse (P z) := by
      simpa only [hu] using contDiffAt_ringInverse ℝ (n := 1) u
    exact hi.comp z hP.contDiffAt
  have hFz : Qo ℝ 1 F z := hF.contDiffAt (hs.mem_nhds hz)
  have hH : Je ℝ H z :=
    ((L.contDiff.contDiffAt.comp z hInv).clm_apply hFz).differentiableAt one_ne_zero
  have hp := h4d (hP.differentiable one_ne_zero z) hH
  rw [hPH, hFeq z hz, aQg z] at hp
  change A z (F z) = A z (P z (H z)) + P z (ahO H z) at hp
  rw [show P z (H z) = F z from congrFun hPH z] at hp
  have hzP : P z (ahO H z) = 0 := by
    apply add_left_cancel (a := A z (F z))
    simpa only [add_zero] using hp.symm
  have hzH : ahO H z = 0 :=
    om1 (hunit z) (by simpa only [map_zero] using hzP)
  exact (jrM hH hzH).differentiableWithinAt
theorem tUN
    {A P : ℂ → E →L[ℂ] E} {F : ℂ → E} {s : Set ℂ} {z0 : ℂ}
    (hs : IsOpen s) (hz0 : z0 ∈ s) (hP : Qj ℝ 1 P)
    (hunit : ∀ z, IsUnit (P z)) (aQg : ∀ z, ahO P z = A z * P z)
    (hF : Qq ℝ 1 F s) (hFeq : ∀ z ∈ s, ahO F z = A z (F z))
    (hnot : ¬∀ᶠ z in 𝓝 z0, F z = 0) :
    ∃ (n : ℕ) (G : ℂ → E), Qo ℝ 1 G z0 ∧ G z0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 z0, F z = (z - z0) ^ n • G z := by
  let H := fun z => Ring.inverse (P z) (F z)
  have hPH (z : ℂ) : P z (H z) = F z := by
    change (P z * Ring.inverse (P z)) (F z) = F z
    rw [Ring.mul_inverse_cancel _ (hunit z)]
    rfl
  have hH : AnalyticAt ℂ H z0 :=
    (tVa hs hP hunit aQg hF hFeq).analyticAt
      (hs.mem_nhds hz0)
  have k2b : ¬∀ᶠ z in 𝓝 z0, H z = 0 := by
    intro hzero
    apply hnot
    filter_upwards [hzero] with z hz
    rw [← hPH z, hz, map_zero]
  obtain ⟨n, g, hg, hg0, xg⟩ :=
    hH.exists_eventuallyEq_pow_smul_nonzero_iff.mpr k2b
  let G := fun z => P z (g z)
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hG : Qo ℝ 1 G z0 :=
    (L.contDiff.contDiffAt.comp z0 hP.contDiffAt).clm_apply
      ((hg.contDiffAt : Qo ℂ 1 g z0).restrict_scalars ℝ)
  refine ⟨n, G, hG, ?_, ?_⟩
  · intro hzero
    apply hg0
    exact om1 (hunit z0) (by simpa only [map_zero] using hzero)
  · filter_upwards [xg] with z hz
    rw [← hPH z, hz, map_smul]
end PoincareMT.amO
end
section
open Set MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem tRN {R : ℝ} (hR : 0 < R)
    (c z : ℂ) :
    (∫ u in closedBall c R, ‖z - u‖⁻¹) ≤ 8 * Real.pi * R := by
  have heq : (∫ u in closedBall c R, ‖z - u‖⁻¹) =
      ∫ v in closedBall (0 : ℂ) R, ‖(c - z) - v‖⁻¹ := by
    calc
      _ = ∫ u : ℂ, (closedBall (0 : ℂ) R).indicator
          (fun v => ‖(c - z) - v‖⁻¹) (c - u) := by
        rw [← integral_indicator measurableSet_closedBall]
        apply integral_congr_ae
        filter_upwards with u
        have hm : c - u ∈ closedBall (0 : ℂ) R ↔ u ∈ closedBall c R := by
          simp [dist_eq_norm, norm_sub_rev]
        have hv : (c - z) - (c - u) = u - z := by ring
        by_cases hu : u ∈ closedBall c R <;>
          simp only [indicator, hm, hu, hv, norm_sub_rev, ↓reduceIte]
      _ = _ := by
        rw [integral_sub_left_eq_self, integral_indicator measurableSet_closedBall]
  rw [heq]
  exact jr8 hR (c - z)
theorem tRO {R : ℝ} (hR : 0 < R) (z w : ℂ) :
    (∫ u in closedBall (0 : ℂ) R, ‖(z - u)⁻¹ - (w - u)⁻¹‖) ≤
      Real.pi * (10 + 8 * R) * Real.sqrt ‖z - w‖ := by
  by_cases hzw : z = w
  · subst w
    simp
  let S := closedBall (0 : ℂ) R
  let d := ‖z - w‖
  let rho := Real.sqrt d
  let A := ball z rho
  let f := fun u : ℂ => ‖(z - u)⁻¹ - (w - u)⁻¹‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hr : 0 < rho := Real.sqrt_pos.mpr hd
  have hi (a c : ℂ) (r : ℝ) :
      IntegrableOn (fun u => ‖a - u‖⁻¹) (closedBall c r) := by
    simpa only [norm_inv, IntegrableOn] using
      ((dPi a).integrableOn_isCompact
        (isCompact_closedBall c r)).norm
  have hf : IntegrableOn f S :=
    (((dPi z).integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) R)).sub
      ((dPi w).integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R))).norm
  have hzi : IntegrableOn (fun u => ‖z - u‖⁻¹) (S ∩ A) :=
    (hi z 0 R).mono_set inter_subset_left
  have hwi : IntegrableOn (fun u => ‖w - u‖⁻¹) (S ∩ A) :=
    (hi w 0 R).mono_set inter_subset_left
  have tRP : (∫ u in S ∩ A, ‖z - u‖⁻¹) ≤ 2 * Real.pi * rho := by
    calc
      _ ≤ ∫ u in A, ‖z - u‖⁻¹ :=
        setIntegral_mono_set ((hi z z rho).mono_set ball_subset_closedBall)
          (ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _))
          (ae_of_all _ fun _ h => h.2)
      _ = _ := k2K z hr.le
  have tRQ : (∫ u in S ∩ A, ‖w - u‖⁻¹) ≤ 8 * Real.pi * rho := by
    calc
      _ ≤ ∫ u in closedBall z rho, ‖w - u‖⁻¹ :=
        setIntegral_mono_set (hi w z rho)
          (ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _))
          (ae_of_all _ fun _ h => ball_subset_closedBall h.2)
      _ ≤ _ := tRN hr z w
  have iJ : (∫ u in S ∩ A, f u) ≤ 10 * Real.pi * rho := by
    calc
      _ ≤ ∫ u in S ∩ A, ‖z - u‖⁻¹ + ‖w - u‖⁻¹ := by
        apply integral_mono_ae (hf.mono_set inter_subset_left) (hzi.add hwi)
        filter_upwards with u
        simpa only [f, norm_inv, Pi.add_apply] using norm_sub_le ((z - u)⁻¹) ((w - u)⁻¹)
      _ = (∫ u in S ∩ A, ‖z - u‖⁻¹) + ∫ u in S ∩ A, ‖w - u‖⁻¹ :=
        integral_add hzi hwi
      _ ≤ _ := by linarith only [tRP, tRQ]
  have tRR : (∫ u in S \ A, ‖w - u‖⁻¹) ≤ 8 * Real.pi * R := by
    calc
      _ ≤ ∫ u in S, ‖w - u‖⁻¹ :=
        setIntegral_mono_set (hi w 0 R)
          (ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _))
          (ae_of_all _ fun _ h => h.1)
      _ ≤ _ := jr8 hR w
  have acH : (∫ u in S \ A, f u) ≤ (d / rho) * (8 * Real.pi * R) := by
    calc
      _ ≤ ∫ u in S \ A, (d / rho) * ‖w - u‖⁻¹ := by
        apply integral_mono_ae (hf.mono_set sdiff_subset)
          (((hi w 0 R).mono_set sdiff_subset).const_mul (d / rho))
        filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball),
          ae_restrict_of_ae (volume.ae_ne z), ae_restrict_of_ae (volume.ae_ne w)]
          with u hu huz huw
        have hzu : z - u ≠ 0 := sub_ne_zero.mpr huz.symm
        have hwu : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
        have jG : rho ≤ ‖z - u‖ := by
          simpa only [A, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hu.2
        have hinv : (z - u)⁻¹ - (w - u)⁻¹ = (w - z) / ((z - u) * (w - u)) := by
          field_simp [hzu, hwu]
          ring
        calc
          f u = (d / ‖z - u‖) * ‖w - u‖⁻¹ := by
            dsimp only [f]
            rw [hinv, norm_div, norm_mul, norm_sub_rev]
            simp only [d, div_eq_mul_inv, mul_inv_rev]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hd.le hr jG) (inv_nonneg.mpr (norm_nonneg _))
      _ = (d / rho) * ∫ u in S \ A, ‖w - u‖⁻¹ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left tRR (div_nonneg hd.le hr.le)
  have hdr : d / rho = rho := by
    apply (div_eq_iff hr.ne').mpr
    simpa only [rho, ← sq] using (Real.sq_sqrt hd.le).symm
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := S) (t := A)
    measurableSet_ball hf
  change (∫ u in S, f u) ≤ _
  rw [← hsplit]
  rw [hdr] at acH
  nlinarith only [iJ, acH]
variable {E : Type*} [Ql E] [Qu ℂ E]
theorem tRS {h : ℂ → E} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : AEStronglyMeasurable h volume)
    (hsupport : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hbound : ∀ u, ‖h u‖ ≤ B) (z w : ℂ) :
    ‖av2 h z - av2 h w‖ ≤
      B * (10 + 8 * R) * Real.sqrt ‖z - w‖ := by
  have hiz := ep6 hh hsupport hbound z
  have hiw := ep6 hh hsupport hbound w
  have hid : Integrable (fun u : ℂ => ((z - u)⁻¹ - (w - u)⁻¹) • h u) := by
    simpa only [sub_smul, Pi.sub_def] using hiz.sub hiw
  have heq : av2 h z - av2 h w =
      (Real.pi : ℂ)⁻¹ • ∫ u in closedBall (0 : ℂ) R,
        ((z - u)⁻¹ - (w - u)⁻¹) • h u := by
    rw [av2, av2, ← smul_sub, ← integral_sub hiz hiw]
    simp_rw [← sub_smul]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [Function.notMem_support.mp (fun h => hu (hsupport h)), smul_zero])).symm
  have hk : IntegrableOn (fun u : ℂ => ‖(z - u)⁻¹ - (w - u)⁻¹‖)
      (closedBall (0 : ℂ) R) :=
    (((dPi z).integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) R)).sub
      ((dPi w).integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R))).norm
  have hint : ‖∫ u in closedBall (0 : ℂ) R, ((z - u)⁻¹ - (w - u)⁻¹) • h u‖ ≤
      (Real.pi * (10 + 8 * R) * Real.sqrt ‖z - w‖) * B := by
    calc
      _ ≤ ∫ u in closedBall (0 : ℂ) R, ‖((z - u)⁻¹ - (w - u)⁻¹) • h u‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u in closedBall (0 : ℂ) R, ‖(z - u)⁻¹ - (w - u)⁻¹‖ * B := by
        apply integral_mono_ae hid.integrableOn.norm (hk.mul_const B)
        filter_upwards with u
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hbound u) (norm_nonneg _)
      _ = (∫ u in closedBall (0 : ℂ) R, ‖(z - u)⁻¹ - (w - u)⁻¹‖) * B :=
        integral_mul_const B _
      _ ≤ _ := mul_le_mul_of_nonneg_right (tRO hR z w) hB
  rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi⁻¹ * ((Real.pi * (10 + 8 * R) * Real.sqrt ‖z - w‖) * B) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by field_simp
theorem tRT {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [Qx B] [NormOneClass B]
    {A : ℂ → B} {R B0 : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B0) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B0) (cQ : 8 * R * B0 < 1 / 2) (z w : ℂ) :
    ‖aAT A z - aAT A w‖ ≤
      (2 * B0) * (10 + 8 * R) * Real.sqrt ‖z - w‖ := by
  have hP := d5U hR hB hA hs hb cQ
  have hPb (u : ℂ) : ‖aAT A u‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (aAT A u) (1 : B)
    rw [norm_one] at hh
    linarith [hP.2.2.1 u]
  have hG : AEStronglyMeasurable (fun u => A u * aAT A u) volume :=
    hA.mul hP.1.aestronglyMeasurable
  have hGs : Function.support (fun u => A u * aAT A u) ⊆
      closedBall (0 : ℂ) R := (Function.support_mul_subset_left _ _).trans hs
  have hGb (u : ℂ) : ‖A u * aAT A u‖ ≤ 2 * B0 := by
    calc
      _ ≤ ‖A u‖ * ‖aAT A u‖ := norm_mul_le _ _
      _ ≤ B0 * 2 := mul_le_mul (hb u) (hPb u) (norm_nonneg _) hB
      _ = _ := mul_comm _ _
  rw [hP.2.1 z, hP.2.1 w, add_sub_add_left_eq_sub]
  exact tRS hR (by positivity) hG hGs hGb z w
theorem tRU {n : ℕ} [Nonempty (Fin n)]
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hA : AEStronglyMeasurable A volume)
    (hs : Function.support A ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖A z‖ ≤ B) (cQ : 8 * R * B < 1 / 2)
    {u : ℂ → Fin n → ℂ}
    {L : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {r : ℝ}
    (hr : 0 < r)
    (hu : Qq ℝ 1 u (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hL : Qq ℝ 1 L (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, IsUnit (L z)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
      ∀ w ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
        ‖Ring.inverse (L z) (aAT A z (u z)) -
          Ring.inverse (L w) (aAT A w (u w))‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let P := aAT A
  let V := fun z => Ring.inverse (L z)
  have hK : Qe K := (isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hKconv : Convex ℝ K := (convex_closedBall (0 : ℂ) r).inter
    ((convex_Ici (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
  have hV : Qq ℝ 1 V K := by
    intro z hz
    obtain ⟨a, ha⟩ := hunit z hz
    have hi : Qo ℝ 1 Ring.inverse (L z) := by
      simpa only [ha] using contDiffAt_ringInverse ℝ (n := 1) a
    exact hi.comp_contDiffWithinAt z (hL z hz)
  obtain ⟨kV, hkV⟩ := hV.exists_lipschitzOnWith one_ne_zero hKconv hK
  obtain ⟨ku, hku⟩ := hu.exists_lipschitzOnWith one_ne_zero hKconv hK
  obtain ⟨Cv0, tRW⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨Cu0, tRY⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  let Cv := max Cv0 0
  let Cu := max Cu0 0
  have hCv : 0 ≤ Cv := le_max_right _ _
  have hCu : 0 ≤ Cu := le_max_right _ _
  have hvb (z : ℂ) (hz : z ∈ K) : ‖V z‖ ≤ Cv :=
    (tRW z hz).trans (le_max_left _ _)
  have hub (z : ℂ) (hz : z ∈ K) : ‖u z‖ ≤ Cu :=
    (tRY z hz).trans (le_max_left _ _)
  have hP := d5U hR hB hA hs hb cQ
  have hPb (z : ℂ) : ‖P z‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (P z) (1 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    rw [norm_one] at hh
    linarith [hP.2.2.1 z]
  let Cg := (2 * B) * (10 + 8 * R)
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  let C := ((kV : ℝ) * 2 * Cu + Cv * 2 * ku) * Real.sqrt (2 * r) + Cv * Cg * Cu
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro z hz w hw
  have hd : ‖z - w‖ ≤ 2 * r := by
    have hh := norm_sub_le z w
    have hz0 := mem_closedBall_zero_iff.mp hz.1
    have hw0 := mem_closedBall_zero_iff.mp hw.1
    linarith
  have hds : ‖z - w‖ ≤ Real.sqrt (2 * r) * Real.sqrt ‖z - w‖ := by
    calc
      _ = Real.sqrt ‖z - w‖ * Real.sqrt ‖z - w‖ :=
        (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)
  have hVd : ‖V z - V w‖ ≤ (kV : ℝ) * ‖z - w‖ := by
    simpa only [dist_eq_norm] using hkV.dist_le_mul z hz w hw
  have hud : ‖u z - u w‖ ≤ (ku : ℝ) * ‖z - w‖ := by
    simpa only [dist_eq_norm] using hku.dist_le_mul z hz w hw
  have hPd : ‖P z - P w‖ ≤ Cg * Real.sqrt ‖z - w‖ :=
    tRT hR hB hA hs hb cQ z w
  have h1 : ‖(V z - V w) (P z (u z))‖ ≤
      ((kV : ℝ) * ‖z - w‖) * (2 * Cu) := by
    calc
      _ ≤ ‖V z - V w‖ * ‖P z (u z)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((kV : ℝ) * ‖z - w‖) * (2 * Cu) := by
        apply mul_le_mul hVd _ (norm_nonneg _) (by positivity)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hPb z) (hub z hz) (norm_nonneg _) (by norm_num))
  have h2 : ‖V w ((P z - P w) (u z))‖ ≤
      Cv * ((Cg * Real.sqrt ‖z - w‖) * Cu) := by
    calc
      _ ≤ ‖V w‖ * ‖(P z - P w) (u z)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cv * ((Cg * Real.sqrt ‖z - w‖) * Cu) := by
        apply mul_le_mul (hvb w hw) _ (norm_nonneg _) hCv
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hPd (hub z hz) (norm_nonneg _) (by positivity))
  have h3 : ‖V w (P w (u z - u w))‖ ≤ Cv * (2 * ((ku : ℝ) * ‖z - w‖)) := by
    calc
      _ ≤ ‖V w‖ * ‖P w (u z - u w)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cv * (2 * ((ku : ℝ) * ‖z - w‖)) := by
        apply mul_le_mul (hvb w hw) _ (norm_nonneg _) hCv
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hPb w) hud (norm_nonneg _) (by norm_num))
  have heq : V z (P z (u z)) - V w (P w (u w)) =
      (V z - V w) (P z (u z)) + V w ((P z - P w) (u z)) + V w (P w (u z - u w)) := by
    simp only [sub_apply, map_sub]
    abel
  change ‖V z (P z (u z)) - V w (P w (u w))‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖(V z - V w) (P z (u z))‖ + ‖V w ((P z - P w) (u z))‖ +
        ‖V w (P w (u z - u w))‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((kV : ℝ) * ‖z - w‖) * (2 * Cu) +
        Cv * ((Cg * Real.sqrt ‖z - w‖) * Cu) +
          Cv * (2 * ((ku : ℝ) * ‖z - w‖)) := add_le_add (add_le_add h1 h2) h3
    _ = ((kV : ℝ) * 2 * Cu + Cv * 2 * ku) * ‖z - w‖ +
        Cv * Cg * Cu * Real.sqrt ‖z - w‖ := by ring
    _ ≤ ((kV : ℝ) * 2 * Cu + Cv * 2 * ku) *
        (Real.sqrt (2 * r) * Real.sqrt ‖z - w‖) +
          Cv * Cg * Cu * Real.sqrt ‖z - w‖ := by
      gcongr
    _ = C * Real.sqrt ‖z - w‖ := by dsimp only [C]; ring
end PoincareMT.amO
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁))
@[simp] theorem ok3 (a : ℝ) :
    aVD F a t₀ = a := by
  simp [aVD]
theorem onD (a b t : ℝ) :
    aVD F a t - aVD F b t =
      Real.exp (-(∫ s in t₀..t, aSJ F s / 2)) * (a - b) := by
  unfold aVD aSJ
  ring
theorem tWv (a error t : ℝ) :
    aVD F (a + error) t = aVD F a t +
      Real.exp (-(∫ s in t₀..t, aSJ F s / 2)) * error := by
  unfold aVD aSJ
  ring
theorem tWw (t : ℝ) :
    StrictMono (fun a => aVD F a t) := by
  intro a b hab
  unfold aVD
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) (Real.exp_pos _)
theorem tWx (t : ℝ) :
    Monotone (fun a => aVD F a t) :=
  (tWw F t).monotone
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def d5M (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  let H := adK F c t x
  let S := afv F c t x
  let P := bxT F c t x
  let D := F.connection t
  let k2 := abB F c t x
  am2 F c t (abB F c t) x -
    2 * (F.metric t).inner (c x t) P P + 2 * k2 ^ 2 -
    2 * D.e4 (c x t) H H + 4 * k2 * D.e4 (c x t) S S +
    2 * D.jW (c x t) H S H S +
    2 * D.j7 D.v9 (c x t) ![H, S, S] -
    4 * D.j7 D.v9 (c x t) ![S, S, H]
structure okX (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) : Prop where
  tPY : ∀ t ∈ Set.Icc a b, ∀ x, 0 < oc F c t x
  tPZ : ∀ t ∈ Set.Ioo a b, ∀ x,
    Qm (fun s ↦ (oc F c s x) ^ 2)
      (-2 * (ajm F c t x + abB F c t x) *
        (oc F c t x) ^ 2) t
  tP0 : ∀ t ∈ Set.Ioo a b, ∀ x,
    Qm (fun s ↦ oc F c s x)
      (-(ajm F c t x + abB F c t x) *
        oc F c t x) t
  commutator : ∀ f : ℝ × ℝ → ℝ,
    Qq ℝ 2 f (Set.univ ×ˢ Set.Ioo a b) → ∀ t ∈ Set.Ioo a b, ∀ x,
      deriv (fun s ↦ ab4 F c s (fun y ↦ f (y, s)) x) t -
        ab4 F c t (fun y ↦ deriv (fun s ↦ f (y, s)) t) x =
          (abB F c t x + ajm F c t x) *
            ab4 F c t (fun y ↦ f (y, t)) x
  tP1 : Qq ℝ ∞
    (fun z : ℝ × ℝ ↦ abB F c z.2 z.1)
    (Set.univ ×ˢ Set.Ioo a b)
  k1W : ∀ t ∈ Set.Ioo a b, ∀ x,
    Qm (fun s ↦ abB F c s x)
      (d5M F c t x) t
structure epu (F : bY n M (Set.Icc a b))
    (c : ℝ → ℝ → M) (K0 K1 K2 : ℝ) : Prop where
  epX : ∀ t ∈ Set.Ioo a b, ∀ x,
    let P := bxT F c t x
    let k2 := abB F c t x
    deriv (fun s ↦ abB F c s x) t ≤
      am2 F c t (abB F c t) x -
        2 * (F.metric t).inner (c x t) P P + 2 * k2 ^ 2 +
        aPK K0 K1 K2 * (k2 + ah2 F c t x)
  kWg : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a b, ∀ x,
    0 < ati F c ε t x
  dPa : ∀ ε : ℝ, 0 < ε → Qq ℝ ∞
    (fun z : ℝ × ℝ ↦ ati F c ε z.2 z.1)
    (Set.univ ×ˢ Set.Ioo a b)
  k1X : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b, ∀ x,
    let P := bxT F c t x
    (ab4 F c t (ati F c ε t) x) ^ 2 ≤
      (F.metric t).inner (c x t) P P
  hOw : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b, ∀ x,
    deriv (fun s ↦ ati F c ε s x) t ≤
      am2 F c t (ati F c ε t) x +
        (ah2 F c t x) ^ 3 +
        aAS K0 K1 K2 * (ati F c ε t x + 1)
  fdw : ∀ t ∈ Set.Icc a b,
    Qr (oc F c t) MeasureTheory.volume 0 c9
  jrF : ∀ t ∈ Set.Icc a b, Qr
    (fun x ↦ ah2 F c t x * oc F c t x)
    MeasureTheory.volume 0 c9
  jrG : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a b,
    Qr (fun x ↦ ati F c ε t x * oc F c t x)
      MeasureTheory.volume 0 c9
  gqO : Qi (aik F c) (Set.Icc a b)
  fcs : Qi (aDk F c) (Set.Icc a b)
  tP2 : ∀ ε : ℝ, 0 < ε →
    Qi (cfE F c ε) (Set.Icc a b)
  joI : ∀ t ∈ Set.Ioo a b,
    Qm (aik F c)
      (-(∫ x in (0 : ℝ)..c9,
        (abB F c t x + ajm F c t x) *
          oc F c t x)) t
  hOG : ∀ t ∈ Set.Ioo a b,
    deriv (aik F c) t ≤ ∫ x in (0 : ℝ)..c9,
      (K2 - abB F c t x) * oc F c t x
  tP3 : ∀ t ∈ Set.Ioo a b,
    deriv (aik F c) t ≤ K2 * aik F c t
  tP4 : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b,
    Je ℝ (cfE F c ε) t
  tP5 : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Ioo a b,
    deriv (cfE F c ε) t ≤
      (aAS K0 K1 K2 + K2) * cfE F c ε t +
        aAS K0 K1 K2 * aik F c t
  k1Y : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a b,
    0 ≤ cfE F c ε t - aDk F c t ∧
      cfE F c ε t - aDk F c t ≤
        ε * aik F c t
  joJ : ∀ s t : ℝ,
    s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      aDk F c t - aDk F c s ≤
        ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
          aAS K0 K1 K2 * aik F c r
  tP6 : ∀ t ∈ Set.Ico a b, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t + h ∈ Set.Icc a b →
      (aDk F c (t + h) - aDk F c t) / h ≤
        (aAS K0 K1 K2 + K2) * aDk F c t +
          aAS K0 K1 K2 * aik F c t + ε
noncomputable def fdz {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) (t : oY.aQq a b) (x : ℝ) :
    Qc (𝓡 (n + 1)) (G.aSI c (x, t)) :=
  G.charts.horizontal (G.aSI c (x, t)) (adK F c t x)
noncomputable def gsD {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) (t : oY.aQq a b) (x : ℝ) :
    Qc (𝓡 (n + 1)) (G.aSI c (x, t)) :=
  G.charts.horizontal (G.aSI c (x, t)) (afv F c t x)
noncomputable def eLX {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) (t : oY.aQq a b) (x : ℝ) :
    Qc (𝓡 (n + 1)) (G.aSI c (x, t)) :=
  let A := (oc F c t x)⁻¹ •
    G.jrx (fun y ↦ G.aSI c (y, t)) (fdz G c t) x
  let S := gsD G c t x
  A - G.metric.inner (G.aSI c (x, t)) A S • S
noncomputable def k1Z {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) (t : oY.aQq a b) (x : ℝ) : ℝ :=
  let H := adK F c t x
  let S := afv F c t x
  let P := eLX G c t x
  let D := F.connection t
  let k2 := abB F c t x
  am2 F c t (abB F c t) x -
    2 * G.metric.inner (G.aSI c (x, t)) P P + 2 * k2 ^ 2 -
    2 * D.e4 (c x t) H H + 4 * k2 * D.e4 (c x t) S S +
    2 * G.connection.jW (G.aSI c (x, t))
      (G.jry c (x, t)) (gsD G c t x)
      (fdz G c t x) (gsD G c t x) +
    2 * D.e4 (c x t) S S * D.e4 (c x t) H H -
    2 * D.j7 D.v9 (c x t) ![S, S, H]
structure okY {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) : Prop where
  wA : okX F c
  jrH : ∀ (t : oY.aQq a b) (x : ℝ),
    G.jry c (x, t) =
      fdz G c t x + G.charts.ajt (G.aSI c (x, t))
  gsE : ∀ (t : oY.aQq a b) (x : ℝ),
    let P := eLX G c t x
    let Pg := bxT F c t x
    G.metric.inner (G.aSI c (x, t)) P P =
      (F.metric t).inner (c x t) Pg Pg +
        ((F.connection t).e4 (c x t) (afv F c t x)
          (adK F c t x)) ^ 2
  k1W : ∀ (t : oY.aQq a b) (x : ℝ),
    Qm (fun s ↦ abB F c s x)
      (k1Z G c t x) t
  k1X : ∀ ε : ℝ, 0 < ε → ∀ (t : oY.aQq a b) (x : ℝ),
    let P := eLX G c t x
    (ab4 F c t (ati F c ε t) x) ^ 2 ≤
      G.metric.inner (G.aSI c (x, t)) P P
def okZ {F : bY n M (Set.Icc a b)}
    (G : oY.aRX F) (c : ℝ → ℝ → M) (K0 K1 K2 : ℝ) : Prop :=
  ∀ (t : oY.aQq a b) (x : ℝ),
    let P := eLX G c t x
    let k2 := abB F c t x
    deriv (fun s ↦ abB F c s x) t ≤
      am2 F c t (abB F c t) x -
        2 * G.metric.inner (G.aSI c (x, t)) P P + 2 * k2 ^ 2 +
        aPK K0 K1 K2 * (k2 + ah2 F c t x)
structure k10 (F : bY n M (Set.Icc a b)) where
  e9 : oY.aRX F
  tP7 : oY.k1U e9
  curves : ∀ c : ℝ → ℝ → M, aeE F c → okY e9 c
  estimates : ∀ K0 K1 K2 : ℝ, 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 →
    awg F K0 K1 K2 →
      ∀ c : ℝ → ℝ → M, aeE F c →
        epu F c K0 K1 K2 ∧ okZ e9 c K0 K1 K2
noncomputable def aoD {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (t x : ℝ) : ℝ :=
  (P.flow.metric t).inner (c x t) (afv P.flow c t x)
    (P.charts.aWi (c x t))
structure ok0 {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (K2 : ℝ) : Prop where
  tA4 : ∀ t ∈ Set.Icc a b, ∀ x, |aoD P c t x| ≤ 1
  evolution : ∀ t ∈ Set.Ioo a b, ∀ x,
    Qm (fun s ↦ aoD P c s x)
      (am2 P.flow c t (aoD P c t) x +
        (abB P.flow c t x + ajm P.flow c t x) *
          aoD P c t x) t
  joL : ∀ t ∈ Set.Ioo a b, ∀ x, 0 ≤ aoD P c t x →
    am2 P.flow c t (aoD P c t) x - K2 * aoD P c t x ≤
      deriv (fun s ↦ aoD P c s x) t
structure ok1 (F : bY n M (Set.Icc a b))
    (circumference K0 K1 K2 : ℝ) where
  product : oY.ac5 F circumference
  joH : oY.kWf product
  bounds : awg product.flow K0 K1 K2
  hOx : k10 product.flow
  k11 : oY.okW product hOx.e9
  slope : ∀ c : ℝ → ℝ → product.charts.Point,
    aeE product.flow c → ok0 product c K2
structure jrv (F : bY n M (Set.Icc a b)) where
  K0 : ℝ
  K1 : ℝ
  K2 : ℝ
  nonnegative : 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2
  bounds : awg F K0 K1 K2
  hOx : k10 F
  jrw : ∀ circumference : ℝ, 0 < circumference →
    Nonempty (ok1 F circumference K0 K1 K2)
def k12 : Prop :=
  ∀ (n : ℕ) (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g), D.adt
def dOo : Prop :=
  ∀ (n : ℕ) (M : Type u) [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] (a b : ℝ)
    (F : bY n M (Set.Icc a b)),
    Qe (Set.univ : Set M) → Nonempty (jrv F)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qt M] [Jb M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure ahf {K : oz n M}
    (S : afq K) where
  limit : ccf n
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  exhaustion : ℕ → Set limit.carrier.carrier
  ae9 : ∀ j,
    letI : Qb limit.carrier.carrier := limit.carrier.topologicalSpace
    IsOpen (exhaustion j)
  bhm : ∀ j,
    letI : Qb limit.carrier.carrier := limit.carrier.topologicalSpace
    IsConnected (exhaustion j)
  aWt : ∀ j,
    letI : Qb limit.carrier.carrier := limit.carrier.topologicalSpace
    Qe (closure (exhaustion j))
  a1H : ∀ j, limit.base ∈ exhaustion j
  aM9 : ∀ j, exhaustion j ⊆ exhaustion (j + 1)
  aR6 : ⋃ j, exhaustion j = Set.univ
  mcz : ∀ j, a9r j ⊆ Set.Iio 0
  iCd : ∀ j,
    a9r j ⊆ a9r (j + 1)
  fpk : ∀ j, (-1 : ℝ) ∈ a9r j
  iCe : ⋃ j, a9r j = Set.Iio 0
  embedding : ∀ j,
    bMQ (K := K) (R := S.rescaling (subsequence j)) limit
      (a9r j ×ˢ exhaustion j)
  wA_time_independent : ∀ j (s t : ℝ) (x : limit.carrier.carrier),
    s ∈ a9r j → t ∈ a9r j → x ∈ exhaustion j →
      ((embedding j).toFun (s, x)).2 = ((embedding j).toFun (t, x)).2
  ay7 : ∀ j,
    (embedding j).toFun (-1, limit.base) =
      (-1, S.base (subsequence j))
  aWC :
    letI : Qb limit.carrier.carrier := limit.carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) limit.carrier.carrier :=
      limit.carrier.chartedSpace
    letI : Qg (𝓡 n) ∞ limit.carrier.carrier := limit.carrier.isManifold
    ∀ q : limit.carrier.carrier, ∀ j r : ℕ,
      ∀ Kc : Set (ℝ × Qa ℝ (Fin n)), Qe Kc →
      Kc ⊆ {p | p.1 ∈ a9r j ∧
        p.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm p.2 ∈ exhaustion j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin n, ∀ p ∈ Kc,
          ‖bUm r
              (bUk
                (embedding k) q a b) Kc p -
            bUm r
              (d5.ahT limit.carrier q
                (fun t x v w ↦ (limit.flow.metric t).inner x v w)
                a b) Kc p‖ < ε
structure awI
    {K : oz n M} (S : afq K) where
  convergence : ahf S
  fS6 : ∀ t : ℝ, t < 0 →
    letI : Qb convergence.limit.carrier.carrier :=
      convergence.limit.carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) convergence.limit.carrier.carrier :=
      convergence.limit.carrier.chartedSpace
    letI : Qg (𝓡 n) ∞ convergence.limit.carrier.carrier :=
      convergence.limit.carrier.isManifold
    ∃ x : convergence.limit.carrier.carrier,
      (convergence.limit.flow.connection t).iQ x ≠ 0
  dFW : mb0 convergence.limit K.kappa
  dFX :
    ∀ t : ℝ, t < 0 →
      letI : Qb convergence.limit.carrier.carrier :=
        convergence.limit.carrier.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) convergence.limit.carrier.carrier :=
        convergence.limit.carrier.chartedSpace
      letI : Qg (𝓡 n) ∞ convergence.limit.carrier.carrier :=
        convergence.limit.carrier.isManifold
      ∀ x : convergence.limit.carrier.carrier, ∃ dR : ℝ,
      Qh
        (fun s ↦ (convergence.limit.flow.connection s).aF x) dR
        (Set.Iio 0) t ∧ 0 ≤ dR
  potential : convergence.limit.carrier.carrier × ℝ → ℝ
  dVB :
    letI : Qb convergence.limit.carrier.carrier :=
      convergence.limit.carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) convergence.limit.carrier.carrier :=
      convergence.limit.carrier.chartedSpace
    letI : Qg (𝓡 n) ∞ convergence.limit.carrier.carrier :=
      convergence.limit.carrier.isManifold
    Qk ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ potential
      (Set.univ ×ˢ Set.Iio 0)
  bMT :
    ∀ t : ℝ, t < 0 →
      letI : Qb convergence.limit.carrier.carrier :=
        convergence.limit.carrier.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) convergence.limit.carrier.carrier :=
        convergence.limit.carrier.chartedSpace
      letI : Qg (𝓡 n) ∞ convergence.limit.carrier.carrier :=
        convergence.limit.carrier.isManifold
      ∀ x : convergence.limit.carrier.carrier,
      ∀ u v : convergence.limit.carrier.tangent x,
        (convergence.limit.flow.connection t).e4 x u v +
            (convergence.limit.flow.connection t).k8
              (fun y ↦ potential (y, t)) x u v +
            (1 / (2 * t)) *
              (convergence.limit.flow.metric t).inner x u v = 0
end PoincareMT
end
section
open scoped ContDiff BigOperators
namespace Poincare.Analysis.Calculus
theorem p5e
    {n : ℕ} {E : Type*} [Ql E] [Qu ℝ E]
    {A : E → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    {x : E} (hA : Qo ℝ ∞ A x) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i j : Fin n, ‖iteratedFDeriv ℝ m (fun y ↦
      A y (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m A x‖ ≤ (n : ℝ) ^ 2 * C := by
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (by simp)
  have h := PoincareMT.atf.fFz
    (iteratedFDeriv ℝ m A x v) (mul_nonneg hC hprod) (fun i j ↦ ?_)
  · simpa only [mul_assoc] using h
  · let ev :
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
        (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.basisFun (Fin n) ℝ i))
    have heq := congrArg (fun T ↦ T v) (ev.iteratedFDeriv_comp_left hA hm)
    change iteratedFDeriv ℝ m (fun y ↦
        A y (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) x v =
      iteratedFDeriv ℝ m A x v (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) at heq
    rw [← heq, ← Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hbound i j) hprod)
end Poincare.Analysis.Calculus
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem ahF.yCt
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J) (hJ : IsOpen J)
    {f : Qa ℝ (Fin n) → M}
    {A : Set (Qa ℝ (Fin n))} (hA : Qe A)
    (hf : ∀ x ∈ A, Qs (𝓡 n) (𝓡 n) ∞ f x)
    {I : Set ℝ} (hI : Qe I) (hIJ : I ⊆ J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I, ∀ x ∈ A,
      ∀ v : Qa ℝ (Fin n),
        (g t).cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ B * ‖v‖ := by
  have hc : Qi
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (I ×ˢ A) := by
    intro p hp
    exact (hg.cbK hJ (hf p.2 hp.2)
      (hIJ hp.1)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hI.prod hA).exists_bound_of_continuousOn
    (f := fun p : ℝ × Qa ℝ (Fin n) =>
      (g p.1).c7 f p.2) hc
  refine ⟨Real.sqrt (max C 0), Real.sqrt_nonneg _, ?_⟩
  intro t ht x hx v
  have hnorm := ((g t).c7 f x).le_opNorm₂ v v
  have hcoeff := (hC (t, x) ⟨ht, hx⟩).trans (le_max_left C 0)
  have hinner : (g t).inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ max C 0 * ‖v‖ ^ 2 := by
    have h := (le_abs_self (((g t).c7 f x) v v)).trans
      (hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)) (norm_nonneg v)))
    change (g t).inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ max C 0 * ‖v‖ * ‖v‖ at h
    simpa only [pow_two, mul_assoc] using h
  exact (Real.sqrt_le_sqrt hinner).trans_eq (by
    rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq (norm_nonneg v)])
end PoincareMT.RiemannianMetric
namespace PoincareMT.adL
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
namespace al3
theorem p5R
    {n : ℕ} {C : ℕ → d5.{0} n} {g : ∀ k, ℝ → (C k).metric}
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T) (c : ℝ)
    (q : G.f9.carrier) (j r : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin n))) (hK : Qe K)
    (hKU : K ⊆ {z | z.1 + c < T ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin n, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r
          (G.f9.ahT q
            (fun t x v w => bX6 G.f9 (C (G.subsequence k))
              (g (G.subsequence k) (t + c)) (G.embedding k) x v w) a b) z -
        iteratedFDeriv ℝ r
          (G.f9.ahT q
            (fun t x v w => G.f9.aGK
              (G.m4.metric (t + c)) x v w) a b) z‖ < ε := by
  let d : ℝ × Qa ℝ (Fin n) := (c, 0)
  let shift : ℝ × Qa ℝ (Fin n) → ℝ × Qa ℝ (Fin n) :=
    fun z => z + d
  have hshift : Ja shift := continuous_id.add continuous_const
  have himage : shift '' K ⊆ {z | z.1 ∈ Iio T ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [mem_setOf_eq, shift, d, Prod.fst_add, Prod.snd_add, add_zero, mem_Iio]
      using hKU hz
  obtain ⟨N, hjN, hN⟩ := G.aWC q j r
    (shift '' K) (hK.image hshift) himage ε hε
  refine ⟨N, hjN, fun k hk a b z hz => ?_⟩
  have hs := hN k hk a b (shift z) (mem_image_of_mem shift hz)
  let f := G.f9.ahT q
    (fun t x v w => bX6 G.f9 (C (G.subsequence k))
      (g (G.subsequence k) t) (G.embedding k) x v w) a b
  let l := G.f9.ahT q
    (fun t x v w => G.f9.aGK (G.m4.metric t) x v w) a b
  change ‖iteratedFDeriv ℝ r f (z + d) - iteratedFDeriv ℝ r l (z + d)‖ < ε at hs
  rw [← iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) r d z,
    ← iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := l) r d z] at hs
  have hadd (u : ℝ × Qa ℝ (Fin n)) : u + d = (u.1 + c, u.2) :=
    Prod.ext rfl (add_zero _)
  have hf : (fun u => f (u + d)) = G.f9.ahT q
      (fun t x v w => bX6 G.f9 (C (G.subsequence k))
        (g (G.subsequence k) (t + c)) (G.embedding k) x v w) a b := by
    funext u
    rw [hadd]
    rfl
  have hl : (fun u => l (u + d)) = G.f9.ahT q
      (fun t x v w => G.f9.aGK (G.m4.metric (t + c)) x v w)
      a b := by
    funext u
    rw [hadd]
    rfl
  rwa [hf, hl] at hs
def translate
    {n : ℕ} {C : ℕ → d5.{0} n} {g : ∀ k, ℝ → (C k).metric}
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T) (c : ℝ) :
    al3 C (fun k t => g k (t + c)) p (T - c) where
  f9 := G.f9
  m4 := G.m4.translate c (by
    rintro _ ⟨t, ht, rfl⟩
    exact show t + c < T by have := ht; change t < T - c at this; linarith)
    ordConnected_Iio ⟨T - c - 2, by simp, T - c - 1, by simp, by linarith⟩
  base := G.base
  subsequence := G.subsequence
  ahP := G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  aWt := G.aWt
  aM9 := G.aM9
  aR6 := G.aR6
  embedding := G.embedding
  bCJ := G.bCJ
  aRj := G.aRj
  a1H := G.a1H
  ay7 := G.ay7
  b12 := by
    intro j K I hK hKj hI hIt ε hε
    have hshift : (fun t : ℝ => t + c) '' I ⊆ Iio T := by
      rintro _ ⟨t, ht, rfl⟩
      have := hIt ht
      change t < T - c at this
      exact show t + c < T by linarith
    obtain ⟨N, hjN, hN⟩ := G.b12 j K
      ((fun t : ℝ => t + c) '' I) hK hKj
      (hI.image (continuous_id.add continuous_const)) hshift ε hε
    exact ⟨N, hjN, fun k hk t ht => hN k hk (t + c) (mem_image_of_mem _ ht)⟩
  aWC := by
    intro q j r K hK hKU ε hε
    exact G.p5R c q j r K hK
      (fun z hz => ⟨by have := (hKU hz).1; change z.1 < T - c at this; linarith,
        (hKU hz).2⟩) ε hε
end al3
namespace ami
local instance afol {κ : ℝ} (S : ami κ)
    (k : ℕ) : ConnectedSpace (S.term k).carrier.carrier := (S.term k).connectedSpace
theorem yFX
    {κ : ℝ} (S : ami κ)
    (G : al3 (fun k => (S.term k).carrier)
      (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
    (q : G.f9.carrier) (j r : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin 3))) (hK : Qe K)
    (hKU : K ⊆ {z | z.1 < 0 ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion j})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin 3, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r
          (G.f9.ahT q
            (fun t x v w => bX6 G.f9
              (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
              (G.embedding k) x v w) a b) z -
        iteratedFDeriv ℝ r
          (G.f9.ahT q
            (fun t x v w => G.f9.aGK
              (G.m4.metric (t + 1)) x v w) a b) z‖ < ε := by
  simpa only [add_sub_cancel_right] using
    G.p5R 1 q j r K hK
      (fun z hz => ⟨by linarith [(hKU hz).1], (hKU hz).2⟩) ε hε
end ami
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fSj where
  kappa : ℝ
  aqS : 0 < kappa
  sequence : ami kappa
structure aFe
    {kappa : ℝ} (S : ami kappa) where
  limit : awl kappa
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  exhaustion : ℕ → Set limit.carrier.carrier
  ae9 : ∀ j,
    let C := limit.carrier
    letI : Qb C.carrier := C.topologicalSpace
    IsOpen (exhaustion j)
  bhm : ∀ j,
    let C := limit.carrier
    letI : Qb C.carrier := C.topologicalSpace
    IsConnected (exhaustion j)
  aWt : ∀ j,
    let C := limit.carrier
    letI : Qb C.carrier := C.topologicalSpace
    Qe (closure (exhaustion j))
  aM9 : ∀ j, exhaustion j ⊆ exhaustion (j + 1)
  aR6 : ⋃ j, exhaustion j = Set.univ
  cRl : ℕ → Set ℝ
  yE2 : ∀ j, ∃ a b : ℝ,
    a < b ∧ cRl j = Set.Icc a b
  yE3 : ∀ j, Qe (cRl j)
  yE4 : ∀ j, cRl j ⊆ Set.Iio 0
  iCd : ∀ j, cRl j ⊆ cRl (j + 1)
  iCe : ⋃ j, cRl j = Set.Iio 0
  embedding : ∀ j,
    aGJ
      (source := S.term (subsequence j)) (target := limit)
      (cRl j ×ˢ exhaustion j)
  a1H : ∀ j, limit.base ∈ exhaustion j
  ay7 : ∀ j t, t ∈ cRl j →
    (embedding j).toFun (t, limit.base) =
      (t, (S.term (subsequence j)).base)
  aWC :
    let C := limit.carrier
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qt C.carrier := C.measurableSpace
    letI : Jb C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : ConnectedSpace C.carrier := limit.connectedSpace
    ∀ q : C.carrier, ∀ j r : ℕ,
      ∀ K : Set (ℝ × Qa ℝ (Fin 3)), Qe K →
      K ⊆ {p | p.1 ∈ cRl j ∧ p.2 ∈ (extChartAt (𝓡 3) q).target ∧
        (extChartAt (𝓡 3) q).symm p.2 ∈ exhaustion j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin 3, ∀ p ∈ K,
          ‖iteratedFDerivWithin ℝ r
              (dDn
                (source := S.term (subsequence k)) (target := limit)
                (embedding k) q a b)
              (cRl j ×ˢ Set.univ) p -
            iteratedFDerivWithin ℝ r
              (d5.ahT C q
                (fun t x v w ↦
                  (limit.flow.flow.metric t).inner x v w) a b)
              (cRl j ×ˢ Set.univ) p‖ < ε
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aGJ
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
variable {kappa : ℝ} {source target : awl kappa}
  {U : Set target.carrier.carrier}
local instance : ConnectedSpace source.carrier.carrier := source.connectedSpace
noncomputable def cvw
    (hU : IsOpen U) (f : target.carrier.carrier → source.carrier.carrier)
    (hinj : InjOn f U) (hf : Jc (𝓡 3) (𝓡 3) ∞ f U)
    (J : Set ℝ) :
    aGJ (source := source) (target := target) (J ×ˢ U) := by
  classical
  let g : source.carrier.carrier → target.carrier.carrier := fun y =>
    if h : U.Nonempty then
      letI : Nonempty U := h.to_subtype
      (Function.invFun (fun x : U => f x) y : U)
    else target.base
  have hf_inj : Function.Injective (fun x : U => f x) := by
    intro x y hxy
    exact Subtype.ext (hinj x.property y.property hxy)
  have hleft : ∀ x ∈ U, g (f x) = x := by
    intro x hx
    let : Nonempty U := ⟨⟨x, hx⟩⟩
    dsimp only [g]
    rw [dif_pos ⟨x, hx⟩]
    exact congrArg Subtype.val (Function.leftInverse_invFun hf_inj ⟨x, hx⟩)
  have bR6 : Qk (𝓡 3) (𝓡 3) ∞ g (f '' U) := by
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
      cBr := ?_ }
  · intro p hp q hq hpq
    exact Prod.ext (congrArg (fun y : ℝ × source.carrier.carrier => y.1) hpq)
      (hinj hp.2 hq.2 (congrArg Prod.snd hpq))
  · intro p hp
    exact Prod.ext rfl (hleft p.2 hp.2)
  · rintro _ ⟨p, hp, rfl⟩
    exact Prod.ext rfl (congrArg f (hleft p.2 hp.2))
  · have buX : Qk (𝓡 3) (𝓡 3) ∞ f U :=
      fun x hx => (hf ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
    exact contMDiffOn_fst.prodMk
      (buX.comp contMDiffOn_snd (fun _ hp => hp.2))
  · apply contMDiffOn_fst.prodMk
    apply bR6.comp contMDiffOn_snd
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem f hp.2
@[simp] theorem yEH
    (hU : IsOpen U) (f : target.carrier.carrier → source.carrier.carrier)
    (hinj : InjOn f U) (hf : Jc (𝓡 3) (𝓡 3) ∞ f U)
    (J : Set ℝ) (t : ℝ) (x : target.carrier.carrier) :
    (cvw hU f hinj hf J).toFun (t, x) = (t, f x) := rfl
@[simp] theorem afnM
    (hU : IsOpen U) (f : target.carrier.carrier → source.carrier.carrier)
    (hinj : InjOn f U) (hf : Jc (𝓡 3) (𝓡 3) ∞ f U)
    (J : Set ℝ) (t : ℝ) (y : source.carrier.carrier) :
    ((cvw hU f hinj hf J).inverse (t, y)).1 = t := rfl
def restrict {domain eyM : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (h : eyM ⊆ domain) :
    aGJ (source := source) (target := target) eyM where
  toFun := e.toFun
  bv0 := e.bv0
  dDu := e.dDu.mono h
  inverse := e.inverse
  tA := fun p hp => e.tA p (h hp)
  z7 := fun q hq => e.z7 q (image_mono h hq)
  cuy := e.cuy.mono h
  cBr := e.cBr.mono (image_mono h)
@[simp] theorem restrict_toFun {domain eyM : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (h : eyM ⊆ domain) : (e.restrict h).toFun = e.toFun := rfl
@[simp] theorem afnN {domain eyM : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (h : eyM ⊆ domain) : (e.restrict h).inverse = e.inverse := rfl
@[simp] theorem afnO
    (hU : IsOpen U) (f : target.carrier.carrier → source.carrier.carrier)
    (hinj : InjOn f U) (hf : Jc (𝓡 3) (𝓡 3) ∞ f U)
    {I J : Set ℝ} (hIJ : I ⊆ J) :
    (cvw hU f hinj hf J).restrict (Set.prod_mono hIJ (Subset.refl U)) =
      cvw hU f hinj hf I := rfl
@[simp] theorem afnP
    {domain eyM : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (h : eyM ⊆ domain) (t : ℝ) (x : target.carrier.carrier)
    (v w : target.carrier.tangent x) :
    dDo (e.restrict h) t x v w =
      dDo e t x v w := rfl
@[simp] theorem afnQ
    {domain eyM : Set (ℝ × target.carrier.carrier)}
    (e : aGJ (source := source) (target := target) domain)
    (h : eyM ⊆ domain) (q : target.carrier.carrier) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3)) :
    dDn (e.restrict h) q a b p =
      dDn e q a b p := rfl
end PoincareMT.aGJ
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
section Generic
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem yGN
    (F : bY n M (Iic 0)) {s : ℝ} (hs : s ≤ 0)
    (x : M) (v : Qc (𝓡 n) x)
    (m5 : ∀ t ∈ Icc s 0, 0 ≤ (F.connection t).e4 x v v) :
    (F.metric 0).cV x v ≤ (F.metric s).cV x v := by
  have hd (t : ℝ) (ht : t ∈ interior (Icc s 0)) :
      Qm (fun u => (F.metric u).inner x v v)
        (-2 * (F.connection t).e4 x v v) t := by
    have ht0 : t < 0 := (show t ∈ Ioo s 0 from by simpa only [interior_Icc] using ht).2
    exact (F.equation t ht0.le x v v).hasDerivAt (Iic_mem_nhds ht0)
  have hanti : AntitoneOn (fun t => (F.metric t).inner x v v) (Icc s 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s 0)
    · intro t ht
      exact (F.equation t ht.2 x v v).continuousWithinAt.mono (fun u hu => hu.2)
    · intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (m5 t (interior_subset ht))
  exact Real.sqrt_le_sqrt (hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
theorem p55
    (F : bY n M (Iic 0)) {s : ℝ} (hs : s ≤ 0) (p : M) (r : ℝ)
    (m5 : ∀ t ∈ Icc s 0, ∀ x ∈ (F.metric s).ball p r,
      ∀ v : Qc (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v) :
    (F.metric s).ball p r ⊆ (F.metric 0).ball p r := by
  simpa only [one_mul] using RiemannianMetric.dxi
    (F.metric s) (F.metric 0) p r 1 zero_lt_one (by
      intro x hx v
      simpa only [one_mul] using F.yGN hs x v
        (fun t ht => m5 t ht x hx v))
end Generic
section iCK
variable {M : Type} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qt M] [Jb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [PreconnectedSpace M]
theorem yGO
    (F : bY 3 M (Iic 0)) (p : M) {s B ρ r : ℝ}
    (hs : s ≤ 0) (hρr : ρ ≤ r)
    (m5 : ∀ t ∈ Icc s 0, ∀ x : M, ∀ v : Qc (𝓡 3) x,
      0 ≤ (F.connection t).e4 x v v)
    (hbound : ∀ t ∈ Icc s 0, ∀ x ∈ (F.metric 0).ball p r,
      (F.connection t).iQ x ≤ B) :
    (F.metric s).e6 ((F.metric s).ball p ρ) ≤
      ENNReal.ofReal (Real.exp (27 * B * (-s))) ^ 3 *
        (F.metric 0).e6 ((F.metric 0).ball p r) := by
  let U := (F.metric 0).ball p r
  let c := Real.exp (27 * B * (-s))
  have hc : 0 < c := Real.exp_pos _
  have hzero : (0 : ℝ) ∈ Icc s 0 := ⟨hs, le_rfl⟩
  have aBW : s ∈ Icc s 0 := ⟨le_rfl, hs⟩
  have yGP (t : ℝ) (ht : t ∈ Icc s 0) (x : M) (hx : x ∈ U)
      (v : Qc (𝓡 3) x) :
      |(F.connection t).e4 x v v| ≤ (27 * B) * (F.metric t).inner x v v := by
    have h := (F.connection t).bxt x v
    have hv : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    have hdim : Module.finrank ℝ (Qc (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound t ht x hx) (by norm_num)) hv)
  have aEm (x : M) (hx : x ∈ U) (v : Qc (𝓡 3) x) :
      (F.metric s).cV x v ≤ c * (F.metric 0).cV x v := by
    simpa only [sub_zero, abs_of_nonpos hs] using
      F.cHS (convex_Icc s 0) (fun _ ht => ht.2)
        x v (27 * B) (fun t ht => yGP t ht x hx v) hzero aBW
  have hU : IsOpen U := by
    let := (F.metric 0).toMetricSpace
    rw [show U = Metric.ball p r from ((F.metric 0).toMetricSpace_ball p r).symm]
    exact Metric.isOpen_ball
  have hvol := (F.metric 0).ckW
    (F.metric s) (OpenPartialHomeomorph.refl M) hU (subset_univ U)
    contMDiffOn_id hc (by
      intro x hx v
      change (F.metric s).cV x (mfderiv (𝓡 3) (𝓡 3) id x v) ≤ _
      rw [mfderiv_id]
      exact aEm x hx v)
    hU.measurableSet (Subset.refl U)
  change (F.metric s).e6 (id '' U) ≤ _ at hvol
  rw [image_id] at hvol
  apply (measure_mono ?_).trans hvol
  intro x hx
  exact (F.p55 hs p ρ
    (fun t ht y _ v => m5 t ht y v) hx).trans_le (ENNReal.ofReal_le_ofReal hρr)
theorem yGM
    (F : bY 3 M (Iic 0)) (κ : ℝ)
    (m5 : ∀ t : ℝ, t ≤ 0 → ∀ x : M, ∀ v : Qc (𝓡 3) x,
      0 ≤ (F.connection t).e4 x v v)
    (hinterior : ∀ t : ℝ, t < 0 → ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ (F.metric t).e6 ((F.metric t).ball p r))
    (p : M) {r : ℝ} (hr : 0 < r)
    (kq : ∀ s ∈ Ioc (-(r ^ 2)) 0, ∀ x ∈ (F.metric 0).ball p r,
      |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ 3) ≤ (F.metric 0).e6 ((F.metric 0).ball p r) := by
  have cQ (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      ENNReal.ofReal (κ * ρ ^ 3) ≤ (F.metric 0).e6 ((F.metric 0).ball p r) := by
    have hleft : ρ ^ 2 - r ^ 2 < 0 := by nlinarith
    have bLB : r⁻¹ ^ 2 ≤ ρ⁻¹ ^ 2 := by
      have hi := (inv_lt_inv₀ hr hρ).mpr hρr
      nlinarith [inv_pos.mpr hρ, inv_pos.mpr hr]
    have aBW (s : ℝ) (hs : s ∈ Ioo (ρ ^ 2 - r ^ 2) 0) :
        ENNReal.ofReal (κ * ρ ^ 3) ≤
          ENNReal.ofReal (Real.exp (27 * r⁻¹ ^ 2 * (-s))) ^ 3 *
            (F.metric 0).e6 ((F.metric 0).ball p r) := by
      have hball : (F.metric s).ball p ρ ⊆ (F.metric 0).ball p r := by
        intro x hx
        exact (F.p55 hs.2.le p ρ
          (fun t ht y _ v => m5 t ht.2 y v) hx).trans_le
            (ENNReal.ofReal_le_ofReal hρr.le)
      have ark := hinterior s hs.2 p ρ hρ (by
        intro t ht x hx
        exact (kq t ⟨by linarith [ht.1, hs.1], ht.2.trans hs.2.le⟩ x
          (hball hx)).trans bLB)
      apply ark.trans
      exact F.yGO p hs.2.le hρr.le
        (fun t ht => m5 t ht.2) (by
          intro t ht x hx
          exact (le_abs_self _).trans (kq t ⟨by nlinarith [ht.1, hs.1], ht.2⟩ x hx))
    have hcoeff : Tendsto (fun s : ℝ =>
        ENNReal.ofReal (Real.exp (27 * r⁻¹ ^ 2 * (-s))) ^ 3)
        (𝓝[<] 0) (𝓝 (1 : ℝ≥0∞)) := by
      have hcont : Ja (fun s : ℝ =>
          ENNReal.ofReal (Real.exp (27 * r⁻¹ ^ 2 * (-s)) ^ 3)) :=
        ENNReal.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id.neg)).pow 3)
      have h : Tendsto (fun s : ℝ =>
          ENNReal.ofReal (Real.exp (27 * r⁻¹ ^ 2 * (-s)) ^ 3))
          (𝓝[<] 0) (𝓝 (1 : ℝ≥0∞)) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (show 𝓝[<] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [ENNReal.ofReal_pow (Real.exp_nonneg _)] using h
    have hlim := ENNReal.Tendsto.mul_const
      (b := (F.metric 0).e6 ((F.metric 0).ball p r)) hcoeff (Or.inl one_ne_zero)
    simp only [one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hleft).filter_mono nhdsWithin_le_nhds] with s hs hsl
    exact aBW s ⟨hsl, hs⟩
  have hcoeff : Tendsto (fun ρ : ℝ => ENNReal.ofReal (κ * ρ ^ 3))
      (𝓝[<] r) (𝓝 (ENNReal.ofReal (κ * r ^ 3))) := by
    have hcont : Ja (fun ρ : ℝ => ENNReal.ofReal (κ * ρ ^ 3)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 3))
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hcoeff
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr hρ
  exact cQ ρ hρ hρr
end iCK
end PoincareMT.bY
end
section
open MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem yxi
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {a b : ℝ} (F : bY n M (Set.Icc a b)) (D : ℝ)
    (f : aZ → M)
    (htrace : ∀ t ∈ Set.Icc a b,
      Integrable (bKW (F.connection t) f) volume)
    (be4 : ∀ t ∈ Set.Icc a b,
      Qh (fun s => aGY (F.metric s) f)
        (-(∫ z : aW, bKW (F.connection t) f z ∂volume))
        (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b,
      |-(∫ z : aW, bKW (F.connection t) f z ∂volume)| ≤
        4 * D * aGY (F.metric t) f) :
    kJV F D f where
  continuous := fun t ht => (be4 t ht).continuousWithinAt
  e4_trace_integrable := htrace
  variation := be4
  sGc := hbound
  sGd := by
    simpa only [neg_mul] using q6.nUT be4
      (fun t ht => (abs_le.mp (hbound t ht)).2) a
  sGe := fun _ hs _ ht hst =>
    q6.nUU be4 (fun t ht => (abs_le.mp (hbound t ht)).2)
      hs ht hst
  sGf := fun _ hs _ ht =>
    q6.nUV be4 hbound hs ht
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem mf3
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [T2Space M] (g : RiemannianMetric n M) (p : M)
    (U : TopologicalSpace.Opens M) {A R T B : ℝ}
    (hT : 0 < T) (hA : 0 < A) (hAR : A < R)
    (hU : (U : Set M) = g.ball p R)
    (G : bY n U (Icc (-T) 0))
    (d7 : ∀ (x : U) (v w : Qc (𝓡 n) x),
      (G.metric 0).inner x v w = g.inner x.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (kq : ∀ s ∈ Icc (-T) 0, ∀ y : U,
      (G.connection s).iQ y ≤ B)
    (hcompact : Qe (closure (g.ball p ((A + R) / 2))))
    (x : U) (hx : x.val ∈ g.ball p A) :
    Qe (closure ((G.metric (-T)).ball x
      ((R - A) / (2 * Real.exp ((n : ℝ) ^ 3 * max B 1 * T))))) := by
  let K : ℝ := max B 1
  let L : ℝ := (n : ℝ) ^ 3 * K
  let E : ℝ := Real.exp (L * T)
  let r : ℝ := (R - A) / (2 * E)
  let ρ : ℝ := (A + R) / 2
  have hE : 0 < E := Real.exp_pos _
  have hr : 0 < r := div_pos (sub_pos.mpr hAR) (mul_pos (by norm_num) hE)
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hR : 0 < R := hA.trans hAR
  have hEr : E * r = (R - A) / 2 := by
    dsimp only [r]
    field_simp [hE.ne']
  let : Qv M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have m5 (s : ℝ) (hs : s ∈ Icc (-T) 0) (y : U)
      (v : Qc (𝓡 n) y) :
      |(G.connection s).e4 y v v| ≤ L * (G.metric s).inner y v v := by
    have hQ : 0 ≤ (G.metric s).inner y v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((G.metric s).pos y v hv).le
    have hnorm := (G.connection s).bxt y v
    have hdim : Module.finrank ℝ (Qc (𝓡 n) y) = n :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((kq s hs y).trans (le_max_left B 1))
        (by positivity)) hQ)
  have acM : (G.metric (-T)).ball x r ⊆ (G.metric 0).ball x (E * r) := by
    have h := G.d7o (convex_Icc (-T) 0) (Subset.refl _)
      x r L (s := -T) (t := 0) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (fun s hs y _ v => m5 s hs y v)
    simpa only [zero_sub, neg_neg, abs_of_nonneg hT.le] using h
  have adr : closure (g.ball p ρ) ⊆ U := by
    have hclosed : IsClosed {y : M | edist p y ≤ ENNReal.ofReal ρ} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    have hsub : g.ball p ρ ⊆ {y : M | edist p y ≤ ENNReal.ofReal ρ} := by
      intro y hy
      change edist p y < ENNReal.ofReal ρ at hy
      exact hy.le
    intro y hy
    rw [hU]
    exact (closure_minimal hsub hclosed hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hρR)
  let Q : Set U := (Subtype.val : U → M) ⁻¹' closure (g.ball p ρ)
  have bGq : Qe Q :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact
      (fun y hy => ⟨⟨y, adr hy⟩, rfl⟩)
  have fpG : IsClosed Q := isClosed_closure.preimage continuous_subtype_val
  apply bGq.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ fpG
  intro y hy
  apply subset_closure
  have hxy : edist x.val y.val < ENNReal.ofReal (E * r) :=
    ((G.metric 0).cN9 g contMDiff_subtype_val d7 x y).trans_lt
      (acM hy)
  change edist p y.val < ENNReal.ofReal ρ
  calc
    edist p y.val ≤ edist p x.val + edist x.val y.val := edist_triangle _ _ _
    _ < ENNReal.ofReal A + ENNReal.ofReal (E * r) := ENNReal.add_lt_add hx hxy
    _ = ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_add hA.le (mul_pos hE hr).le, hEr]
      congr 1
      dsimp [ρ]
      ring
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M30
theorem j0L
    (axL : bvE.{u}) (n m : ℕ) (B T r δ : ℝ)
    (hT : 0 < T) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ (G : bY n M (Icc (-T) 0)) (V : Set M),
        (∀ x ∈ V, Qe (closure ((G.metric (-T)).ball x r))) →
        (∀ s ∈ Icc (-T) 0, ∀ y : M, (G.connection s).iQ y ≤ B) →
        ∀ s ∈ Icc (-T + δ) 0, ∀ x ∈ V,
          (G.connection s).aah m x ≤ D := by
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  obtain ⟨C, hC, hlocal⟩ := axL n m K (T * K) r hK (mul_pos hT hK) hr
  refine ⟨C / δ ^ ((m : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ G V hcompact kq s hs x hx
  have hshift : (fun t : ℝ => t + -T) '' Icc 0 T ⊆ Icc (-T) 0 := by
    rintro _ ⟨t, ht, rfl⟩
    constructor <;> linarith [ht.1, ht.2]
  have hne : (Icc (0 : ℝ) T).Nontrivial :=
    ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne'.symm⟩
  let dF9 := G.translate (-T) hshift ordConnected_Icc hne
  have uj : T ≤ (T * K) / K := by
    rw [mul_div_cancel_right₀ _ hK.ne']
  have bBP : Qe (closure ((dF9.metric 0).ball x r)) := by
    simpa only [dF9, bY.translate, zero_add] using hcompact x hx
  have bl8 : ∀ t ∈ Icc 0 T, ∀ y ∈ (dF9.metric 0).ball x r,
      (dF9.connection t).iQ y ≤ K := by
    intro t ht y _
    exact (kq (t + -T) (by constructor <;> linarith [ht.1, ht.2]) y).trans
      (le_max_left B 1)
  have hs' : s + T ∈ Ioc 0 T := by
    constructor <;> linarith [hs.1, hs.2]
  have hx' : x ∈ (dF9.metric 0).ball x (r / 2) := by
    change (dF9.metric 0).edist x x < ENNReal.ofReal (r / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have h := hlocal M T hT uj dF9 x bBP bl8 (s + T) hs' x hx'
  change (G.connection (s + T + -T)).aah m x ≤ _ at h
  rw [add_neg_cancel_right] at h
  apply h.trans
  apply div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hδ _)
  exact Real.rpow_le_rpow hδ.le (by linarith [hs.1]) (by positivity)
end PoincareMT.M30
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.RiemannianMetric
theorem yN4
    {n : ℕ} {M : Type u} {N : Type v}
    [Qb M] [Qb N] [T3Space M] [T3Space N]
    [Qt M] [Jb M] [SecondCountableTopology M]
    [Qt N] [Jb N]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [Qd (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qn M N) (p : M) {r R C : ℝ}
    (_hr : 0 < r) (hR : 0 < R) (hC : 0 < C) (hCr : C * r < R)
    (hcompact : Qe (closure (g.ball p R)))
    (hsource : closure (g.ball p R) ⊆ e.source)
    (he : ∀ x ∈ e.source, Qs (𝓡 n) (𝓡 n) 1 e x)
    (hei : ∀ y ∈ e.target, Qs (𝓡 n) (𝓡 n) 1 e.symm y)
    (hbound : ∀ x ∈ closure (g.ball p R), ∀ v : Qc (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v ∧
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)) :
    h.e6 (h.ball (e p) r) ≤
      ENNReal.ofReal C ^ n * g.e6 (g.ball p (C * r)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball (a : ℝ) : IsOpen (g.ball p a) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨fun x hx => (he x hx).mdifferentiableAt (by norm_num) |>.mdifferentiableWithinAt,
      fun y hy => (hei y hy).mdifferentiableAt (by norm_num) |>.mdifferentiableWithinAt⟩
  have hinv := g.cGW h e hed hsource
    (fun x hx v => (hbound x hx v).2)
  have hcover := g.dcr h e p
    hR hC hCr hcompact hsource hei hinv
  have cQ : g.ball p (C * r) ⊆ g.ball p R :=
    fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hCr.le)
  apply (measure_mono hcover).trans
  exact g.ckW h e (hball R)
    (subset_closure.trans hsource)
    (fun x hx => (he x hx).contMDiffWithinAt) hC
    (fun x hx v => (hbound x (subset_closure hx) v).1)
    (hball (C * r)).measurableSet cQ
theorem yN5
    {n : ℕ} {M : Type u} {N : ℕ → Type v}
    [Qb M] [∀ k, Qb (N k)]
    [T3Space M] [∀ k, T3Space (N k)]
    [Qt M] [Jb M] [SecondCountableTopology M]
    [∀ k, Qt (N k)] [∀ k, Jb (N k)]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [∀ k, Qd (Qa ℝ (Fin n)) (N k)]
    [∀ k, Qg (𝓡 n) ∞ (N k)]
    (g : RiemannianMetric n M) (h : ∀ k, RiemannianMetric n (N k))
    (e : ∀ k, Qn M (N k))
    (hcomplete : mC g) (p : M) {r : ℝ} (hr : 0 < r) (kappa : ℝ)
    (he : ∀ k x, x ∈ (e k).source → Qs (𝓡 n) (𝓡 n) 1 (e k) x)
    (hei : ∀ k y, y ∈ (e k).target → Qs (𝓡 n) (𝓡 n) 1 (e k).symm y)
    (mK : ∀ K : Set M, Qe K → ∀ C : ℝ, 1 < C → ∀ᶠ k in atTop,
      K ⊆ (e k).source ∧ ∀ x ∈ K, ∀ v : Qc (𝓡 n) x,
        (h k).cV (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤
          C * g.cV x v ∧
        g.cV x v ≤
          C * (h k).cV (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v))
    (z9 : ∀ rho : ℝ, 0 < rho → rho < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (kappa * rho ^ n) ≤
        (h k).e6 ((h k).ball (e k p) rho)) :
    ENNReal.ofReal (kappa * r ^ n) ≤ g.e6 (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have cQ (rho : ℝ) (jD : 0 < rho) (bQk : rho < r) :
      ENNReal.ofReal (kappa * rho ^ n) ≤ g.e6 (g.ball p r) := by
    have eSY (C : ℝ) (hC : 1 < C) (hCr : C * rho < r) :
        ENNReal.ofReal (kappa * rho ^ n) ≤
          ENNReal.ofReal C ^ n * g.e6 (g.ball p r) := by
      let R := C * rho + 1
      have hCp : 0 < C := zero_lt_one.trans hC
      have hR : 0 < R := by dsimp only [R]; positivity
      have hclosed : IsClosed {x : M | g.edist p x ≤ ENNReal.ofReal R} :=
        isClosed_le (continuous_const.edist continuous_id) continuous_const
      have hcompact : Qe (closure (g.ball p R)) :=
        (g.aEl hcomplete p R).of_isClosed_subset
          isClosed_closure (closure_minimal
            (fun y hy => (show g.edist p y < ENNReal.ofReal R from hy).le) hclosed)
      obtain ⟨k, hk, hv⟩ :=
        ((mK _ hcompact C hC).and (z9 rho jD bQk)).exists
      have j4 := g.yN4
        (h k) (e k) p jD hR hCp (by dsimp only [R]; linarith)
        hcompact hk.1 (he k) (hei k) hk.2
      have hsub : g.ball p (C * rho) ⊆ g.ball p r :=
        fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hCr.le)
      exact hv.trans (j4.trans (mul_le_mul' le_rfl (measure_mono hsub)))
    have aoK : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n) (𝓝 1) (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one, one_pow] using
        ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal).tendsto 1
    have abE : Tendsto
        (fun C : ℝ => ENNReal.ofReal C ^ n * g.e6 (g.ball p r))
        (𝓝[>] 1) (𝓝 (g.e6 (g.ball p r))) := by
      have h := ENNReal.Tendsto.mul aoK (Or.inl one_ne_zero)
        (tendsto_const_nhds (x := g.e6 (g.ball p r)))
        (Or.inr ENNReal.one_ne_top)
      simpa only [one_mul] using h.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto abE
    have hCr : ∀ᶠ C : ℝ in 𝓝 1, C * rho < r :=
      (continuous_id.mul continuous_const).continuousAt.eventually_lt_const
        (by change 1 * rho < r; simpa only [one_mul] using bQk)
    filter_upwards [self_mem_nhdsWithin, hCr.filter_mono nhdsWithin_le_nhds]
      with C hC yN6
    exact eSY C hC yN6
  have aao : Tendsto (fun rho : ℝ => ENNReal.ofReal (kappa * rho ^ n))
      (𝓝 r) (𝓝 (ENNReal.ofReal (kappa * r ^ n))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow n))).tendsto r
  apply le_of_tendsto (x := 𝓝[<] r) (aao.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with rho bQk jD
  exact cQ rho jD bQk
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yLA
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qg (𝓡 n) ∞ M]
    [T3Space M] [SecondCountableTopology M]
    [Qt M] [Jb M]
    {T B rho v : ℝ} (G : bY n M (Icc (-T) 0))
    (hT : 0 < T) (p : M)
    (kq : ∀ t ∈ Icc (-T) 0, ∀ x : M,
      (G.connection t).iQ x ≤ B)
    (z9 : ENNReal.ofReal v ≤
      (G.metric 0).e6 ((G.metric 0).ball p rho)) :
    let L : ℝ := (n : ℝ) ^ 3 * max B 1
    ∀ s ∈ Icc (-T) 0,
      (G.metric 0).ball p rho ⊆
        (G.metric s).ball p (Real.exp (L * T) * rho) ∧
      ENNReal.ofReal (Real.exp (-((n : ℝ) * L * T)) * v) ≤
        (G.metric s).e6
          ((G.metric s).ball p (Real.exp (L * T) * rho)) := by
  dsimp only
  let L : ℝ := (n : ℝ) ^ 3 * max B 1
  let E : ℝ := Real.exp (L * T)
  have hL : 0 ≤ L := mul_nonneg (by positivity)
    (zero_le_one.trans (le_max_right B 1))
  have hE : 0 < E := Real.exp_pos _
  have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have m5 (t : ℝ) (ht : t ∈ Icc (-T) 0) (x : M)
      (w : Qc (𝓡 n) x) :
      |(G.connection t).e4 x w w| ≤ L * (G.metric t).inner x w w := by
    have hQ : 0 ≤ (G.metric t).inner x w w := by
      by_cases hw : w = 0
      · subst w; simp
      · exact ((G.metric t).pos x w hw).le
    have hnorm := (G.connection t).bxt x w
    have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((kq t ht x).trans (le_max_left B 1))
        (by positivity)) hQ)
  intro s hs
  have bWB : |s| ≤ T := by
    rw [abs_of_nonpos hs.2]
    linarith [hs.1]
  have hexp : Real.exp (L * |s|) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB hL)
  have yI (x : M) (w : Qc (𝓡 n) x) :
      (G.metric 0).cV x w ≤ E * (G.metric s).cV x w := by
    have h := G.cHS (convex_Icc (-T) 0)
      (Subset.refl _) x w L (fun t ht => m5 t ht x w) hs hzero
    simp only [zero_sub, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  have aEm (x : M) (w : Qc (𝓡 n) x) :
      (G.metric s).cV x w ≤ E * (G.metric 0).cV x w := by
    have h := G.cHS (convex_Icc (-T) 0)
      (Subset.refl _) x w L (fun t ht => m5 t ht x w) hzero hs
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  let U := (G.metric 0).ball p rho
  have hsubset : U ⊆ (G.metric s).ball p (E * rho) :=
    (G.metric 0).dxi (G.metric s) p rho E hE
      (fun x _ w => aEm x w)
  refine ⟨hsubset, ?_⟩
  have hU : IsOpen U := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(G.metric 0).toRiemannianMetric⟩
    let : Qz (Qa ℝ (Fin n))
        (Qc (𝓡 n) : M → Type _) :=
      ⟨⟨(G.metric 0).inner, (G.metric 0).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    change IsOpen {x : M | edist p x < ENNReal.ofReal rho}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hvol := (G.metric s).ckW
    (G.metric 0) (OpenPartialHomeomorph.refl M) hU (subset_univ U)
    contMDiffOn_id hE (by
      intro x _ w
      change (G.metric 0).cV x (mfderiv (𝓡 n) (𝓡 n) id x w) ≤ _
      rw [mfderiv_id]
      exact yI x w)
    hU.measurableSet (Subset.refl U)
  change (G.metric 0).e6 (id '' U) ≤ _ at hvol
  rw [image_id] at hvol
  have aE3 := z9.trans
    (hvol.trans (mul_le_mul_right (MeasureTheory.measure_mono hsubset) _))
  have mdI : ENNReal.ofReal E ^ n ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hE)
  have mdJ : ENNReal.ofReal E ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have cZc := (ENNReal.div_le_iff' mdI mdJ).mpr aE3
  rw [← ENNReal.ofReal_pow hE.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hE n)] at cZc
  have aoK : E ^ n = Real.exp ((n : ℝ) * L * T) := by
    dsimp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have b8K : v / E ^ n = Real.exp (-((n : ℝ) * L * T)) * v := by
    rw [aoK, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_comm _ _
  rwa [b8K] at cZc
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yMD
    {n : ℕ} {s' s : ℝ}
    (aEf : axa n s' s)
    {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (aEf.sequence.carrier k).carrier (J k))
    (d7 : ∀ k,
      (aeN k).metric 0 = (aEf.sequence.flow k).flow.metric 0)
    {a b : ℝ} (hab : a < 0 ∧ 0 < b)
    (htime : ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (kq : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Ioo a b, ∀ x : (aEf.sequence.carrier k).carrier,
        ((aeN k).connection t).iQ x ≤ K) :
    ∃ (N : ℕ) (hsub : ∀ k, Ioo a b ⊆ J (k + N)),
      ∃ H : axa n a b,
        H.sequence = eyR aEf.sequence.carrier aeN
          (fun k => (aEf.sequence.flow k).base) N hsub
          (hab.1.trans hab.2) := by
  obtain ⟨N, hsub⟩ := dpi htime
  let S := eyR aEf.sequence.carrier aeN
    (fun k => (aEf.sequence.flow k).base) N hsub (hab.1.trans hab.2)
  have hball (k : ℕ) (r : ℝ) :
      (S.flow k).azx r = (aEf.sequence.flow (k + N)).azx r := by
    change (aEf.sequence.carrier (k + N)).bXB
      ((aeN (k + N)).metric 0) (aEf.sequence.flow (k + N)).base r = _
    rw [d7]
    rfl
  have z9 (k : ℕ) (r : ℝ) :
      (S.flow k).c2e r = (aEf.sequence.flow (k + N)).c2e r := by
    change (aEf.sequence.carrier (k + N)).cg9
      ((aeN (k + N)).metric 0) ((S.flow k).azx r) = _
    rw [hball, d7, ← aEf.dTu (k + N)]
    rfl
  obtain ⟨K, hK, kq⟩ := kq
  have htail := (Filter.tendsto_add_atTop_nat N).eventually kq
  let H : axa n a b := {
    aTF := hab
    sequence := S
    dTu := fun _ => rfl
    dpo := by
      intro A hA
      filter_upwards [(Filter.tendsto_add_atTop_nat N).eventually
        (aEf.dpo A hA)] with k hk
      change Qe (closure ((S.flow k).azx A))
      rw [hball]
      exact hk
    evx := by
      intro A _ I _ _ _ hI
      refine ⟨K, hK, ?_⟩
      filter_upwards [htail] with k hk
      refine ⟨aNa.refl (S.flow k)
        (I ×ˢ (S.flow k).azx A), fun _ _ => rfl, ?_⟩
      exact ⟨hK, fun t ht x _ => hk t (hI ht) x⟩
    cmZ := by
      intro A _
      refine ⟨K, hK, ?_⟩
      filter_upwards [htail] with k hk
      dsimp only
      intro _ _ t ht x _
      exact hk t ht x
    cSE := by
      obtain ⟨r, κ, hr, hκ, hvol⟩ := aEf.cSE
      refine ⟨r, κ, hr, hκ, ?_⟩
      filter_upwards [(Filter.tendsto_add_atTop_nat N).eventually hvol] with k hk
      rw [z9]
      exact hk }
  exact ⟨N, hsub, H, rfl⟩
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fYP
    (S : aew.{u}) (epsilon C : ℝ) where
  branch : ∀ k, da2 (S.flow k)
  canonical : ∀ k, c0I
    (S.flow k) epsilon C (S.base k).1 (S.base k).2
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qt M] [Jb M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem djY (A : nJ g) (hcomplete : mC g) :
    Qe (closure A.carrier) := by
  obtain ⟨x, hx⟩ := A.aA1
  apply (g.aEl hcomplete x
    (A.aan * A.connection.aF x ^ (-1 / 2 : ℝ))).of_isClosed_subset
    isClosed_closure
  exact fun _ hy => A.pes le_rfl (A.aWy hx) hy
end PoincareMT.nJ
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qt M] [Jb M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem wes (A : nJ g) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ A.carrier, a ≤ A.connection.aF x := by
  obtain ⟨p, hp⟩ := A.aA1
  have hp' := A.aWy hp
  have hpos := A.ahx p hp'
  refine ⟨A.connection.aF p / A.aan,
    div_pos hpos A.axN, fun x hx => ?_⟩
  apply (div_le_iff₀ A.axN).mpr
  simpa only [mul_comm] using (A.cSp hx hp').le
theorem wek (A : nJ g)
    {f : ℕ → M → ℝ}
    (hconv : Qp f A.connection.aF atTop A.carrier) :
    ∀ᶠ k in atTop,
      (∀ x ∈ A.carrier, 0 < f k x) ∧
      ∃ b : ℝ, b < A.aan ∧
        ∀ x ∈ A.carrier, ∀ y ∈ A.carrier, f k y ≤ b * f k x := by
  obtain ⟨a, ha, jG⟩ := A.wes
  obtain ⟨b, hb, hratio⟩ := A.aKj
  obtain ⟨p, hp⟩ := A.aA1
  have hp' := A.aWy hp
  have ae6m : 1 ≤ b := by
    have h := hratio p hp' p hp'
    have hpos := A.ahx p hp'
    nlinarith
  have hC : 0 < A.aan := A.axN
  let B := (b + A.aan) / 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hBC : B < A.aan := by dsimp [B]; linarith
  let δ := min (a / 2) (a * (A.aan - b) / (4 * (A.aan + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ ≤ a / 2 := min_le_left _ _
  have hδC : 4 * (A.aan + 1) * δ ≤ a * (A.aan - b) := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (A.aan + 1))).mp
      (show δ ≤ a * (A.aan - b) / (4 * (A.aan + 1)) from
        min_le_right _ _)
    nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv δ hδ] with k hk
  have lZ (x : M) (hx : x ∈ A.carrier) :
      |f k x - A.connection.aF x| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hk x hx
  refine ⟨?_, B, hBC, ?_⟩
  · intro x hx
    have h := (abs_lt.mp (lZ x hx)).1
    have hl := jG x hx
    linarith
  · intro x hx y hy
    have hfx := (abs_lt.mp (lZ x hx)).1
    have hfy := (abs_lt.mp (lZ y hy)).2
    have hr := hratio x hx y hy
    have hl := jG x hx
    have aby := mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl)
    have hBδ := mul_le_mul_of_nonneg_right hBC.le hδ.le
    have hBx := mul_nonneg hB.le (show 0 ≤ f k x -
      A.connection.aF x + δ by linarith)
    dsimp only [B] at hBδ hBx ⊢
    nlinarith
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qt M] [Jb M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
noncomputable def au4 (g : RiemannianMetric 3 M) (X : Set M) : ℝ :=
  sSup (Set.range (fun p : X × X => ENNReal.toReal (g.edist p.1 p.2)))
noncomputable def fjK (g : RiemannianMetric 3 M)
    (D : aO g) : ℝ :=
  sSup (Set.range D.aF)
structure amh (K : oz 3 M) (t : ℝ)
    (epsilon : ℝ) where
  agF : t ≤ 0
  center : M
  duration : ℝ
  cRJ : 0 < duration
  d92 :
    duration * (K.flow.connection t).aF center = 1
  adU : d9 (K.flow.metric t)
  bhz : adU.center = center
  aZU : adU.epsilon = epsilon
  bPO : adU.connection = K.flow.connection t
  aj0 : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
    (fun u z v w ↦ (K.flow.connection t).aF center *
      oP
        (K.flow.metric (t + u / (K.flow.connection t).aF center))
        adU.cO z v w)
structure dcn (K : oz 3 M) (t : ℝ)
    (epsilon C : ℝ) where
  agF : t ≤ 0
  epsilon_pos : 0 < epsilon
  an2 : 0 < C
  cap : nJ (K.flow.metric t)
  aPS : cap.epsilon = epsilon
  aan : cap.aan ≤ C
  center : M
  eu0 : center ∈ cap.core
  ahx : ∀ x ∈ cap.carrier,
    0 < (K.flow.connection t).aF x
  jJK : aog (K.flow.metric t) cap.carrier <
    ENNReal.ofReal (C * aem (K.flow.metric t)
      (K.flow.connection t) cap.carrier ^ (-1 / 2 : ℝ))
  aKj : ∀ x ∈ cap.carrier, ∀ y ∈ cap.carrier,
    (K.flow.connection t).aF y ≤
      C * (K.flow.connection t).aF x
  aUB :
    m7 (K.flow.metric t) cap.carrier ≤
      ENNReal.ofReal C *
        ENNReal.ofReal (aem (K.flow.metric t)
          (K.flow.connection t) cap.carrier) ^ (-3 / 2 : ℝ)
  aND : ∀ x ∈ cap.carrier,
    aje (K.flow.metric t) (K.flow.connection t) x ≤
      C * ((K.flow.connection t).aF x) ^ (3 / 2 : ℝ)
  aUC : ∀ x ∈ cap.carrier,
    |(K.flow.connection t).laplacian
        (K.flow.connection t).aF x +
        2 * (K.flow.connection t).z6 x| ≤
      C * ((K.flow.connection t).aF x) ^ 2
  lCe : ∀ y ∈ cap.core, ∃ r : ℝ, 0 < r ∧
    aem (K.flow.metric t) (K.flow.connection t)
      ((K.flow.metric t).ball y r) = r⁻¹ ^ 2 ∧
    (K.flow.metric t).ball y r ⊆ cap.carrier ∧
    Qe (closure ((K.flow.metric t).ball y r)) ∧
    ENNReal.ofReal (C⁻¹ * r ^ 3) ≤
      m7 (K.flow.metric t) ((K.flow.metric t).ball y r)
structure v5R (K : oz 3 M) (t epsilon C : ℝ) where
  agF : t ≤ 0
  epsilon_pos : 0 < epsilon
  an2 : 0 < C
  carrier : Set M
  cap : dcn K t epsilon C
  iG : auu (K.flow.metric t) ∅
  v5S : cap.cap.carrier ⊆ carrier
  iG_carrier : iG.carrier ⊆ carrier
  aCZ_union : carrier = cap.cap.carrier ∪ iG.carrier
  connected : IsConnected carrier
  aJb_side : Bool
  aJb : baL cap.cap iG aJb_side
structure v5U (K : oz 3 M)
    (t epsilon C : ℝ) where
  agF : t ≤ 0
  epsilon_pos : 0 < epsilon
  an2 : 0 < C
  carrier : Set M
  as9 : dcn K t epsilon C
  azi : dcn K t epsilon C
  iG : auu (K.flow.metric t) ∅
  fSl : as9.cap.carrier ⊆ carrier
  fSm : azi.cap.carrier ⊆ carrier
  iG_subset : iG.carrier ⊆ carrier
  aCZ_union : carrier = as9.cap.carrier ∪ iG.carrier ∪ azi.cap.carrier
  fSn : Disjoint as9.cap.vQ azi.cap.vQ
  connected : IsConnected carrier
  compact : Qe carrier
  eu1 : baL as9.cap iG false
  eR2 : baL azi.cap iG true
structure v5V (K : oz 3 M) (t epsilon : ℝ) where
  agF : t ≤ 0
  epsilon_pos : 0 < epsilon
  iG : auu (K.flow.metric t) Set.univ
  fjL : ∀ x : M, ∃ N : amh K t epsilon,
    N.center = x ∧ x ∈ iG.carrier
structure o9L (K : oz 3 M) where
  aQD : Type u
  bAN : Qb aQD
  bF1 : Qd (Qa ℝ (Fin 3)) aQD
  bTy : Qg (𝓡 3) ∞ aQD
  jJL : RiemannianMetric 3 vG
  o9M : aO jJL
  v5W : aC7 jJL o9M
  cgZ : RiemannianMetric 3 aQD
  dDe : aO cgZ
  gCw :
    Diffeomorph (𝓡 3) (𝓡 3) aQD M ∞
  group : Type u
  imt : Fintype group
  imu : Group group
  action : group → vG → vG
  lCf : ∀ x, action 1 x = x
  lCg : ∀ a b x, action (a * b) x = action a (action b x)
  imv : ∀ a x, action a x = x → a = 1
  cSo : ∀ a, ContMDiff (𝓡 3) (𝓡 3) ∞ (action a)
  lCh : ∀ a x y, dist (action a x) (action a y) = dist x y
  v5X : ∀ a, ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
    Matrix.det A = 1 ∧ ∀ x : vG,
      (action a x).1 = Matrix.mulVec A x.1
  quotient_map : vG → aQD
  eR3 : Function.Surjective quotient_map
  do7 : ContMDiff (𝓡 3) (𝓡 3) ∞ quotient_map
  lCi : ∀ x u v,
    cgZ.inner (quotient_map x)
      (mfderiv (𝓡 3) (𝓡 3) quotient_map x u)
      (mfderiv (𝓡 3) (𝓡 3) quotient_map x v) =
      jJL.inner x u v
  imw : ∀ x u v,
    (K.flow.metric 0).inner (gCw x)
      (mfderiv (𝓡 3) (𝓡 3) gCw x u)
      (mfderiv (𝓡 3) (𝓡 3) gCw x v) =
      cgZ.inner x u v
  lCj : ∀ x y : vG,
    gCw (quotient_map x) =
      gCw (quotient_map y) ↔
      ∃ a : group, action a x = y
structure lCk (K : oz 3 M)
    (C : ℝ) where
  component :
    Nonempty (aDp bay.bFK (Set.univ : Set M)) ∨
      Nonempty (aDp bay.boG
        (Set.univ : Set M))
  esQ : ∀ x : M,
    au4 (K.flow.metric 0) Set.univ <
      C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
noncomputable def pgb (ε : ℝ) :
    axX ε ≃ₜ (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ : Set e8) :=
  ((Homeomorph.Set.univ aZ).symm.prodCongr
    (Homeomorph.refl (Ioo (-ε⁻¹) ε⁻¹))).trans
      (Homeomorph.Set.prod univ (Ioo (-ε⁻¹) ε⁻¹)).symm
@[simp] theorem ae6G (ε : ℝ) (z : axX ε) :
    (pgb ε z : e8) = (z.1, (z.2 : ℝ)) := rfl
noncomputable def dS6 {M : Type*} [Qb M]
    {ε : ℝ} (e : Qn e8 M)
    (hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) : axX ε ≃ₜ e.target :=
  (pgb ε).trans
    ((Homeomorph.setCongr hsource.symm).trans e.toHomeomorphSourceTarget)
@[simp] theorem pgc {M : Type*} [TopologicalSpace M]
    {ε : ℝ} (e : Qn e8 M)
    (hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) (z : axX ε) :
    (dS6 e hsource z : M) = e (z.1, (z.2 : ℝ)) := rfl
theorem eu3 {M : Type*} [Qb M]
    {ε : ℝ} (e : Qn e8 M)
    (hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) {x : M} (hx : x ∈ e.target) :
    e.symm x ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := by
  rw [← hsource]
  exact e.map_target hx
@[simp] theorem eR6 {M : Type*} [TopologicalSpace M]
    {ε : ℝ} (e : Qn e8 M)
    (hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) (z : axX ε) :
    e.symm (dS6 e hsource z) = (z.1, (z.2 : ℝ)) := by
  rw [pgc]
  apply e.left_inv
  rw [hsource]
  exact ⟨mem_univ _, z.2.property⟩
@[simp] theorem fjQ {M : Type*} [TopologicalSpace M]
    {ε : ℝ} (e : Qn e8 M)
    (hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) (x : M) (hx : x ∈ e.target) :
    dS6 e hsource
      ((e.symm x).1, ⟨(e.symm x).2, (eu3 e hsource hx).2⟩) =
      ⟨x, hx⟩ := by
  apply Subtype.ext
  exact e.right_inv hx
namespace adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {a b : ℝ} {S : auw 3 a b}
noncomputable def evn (G : adL S)
    (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (ε : ℝ) (k : ℕ) :
    Qn e8 (S.carrier (G.subsequence k)).carrier :=
  (Φ.toHomeomorph.toOpenPartialHomeomorph.trans
    ((G.embedding k).baT (G.ae9 k) hzero)).restrOpen
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) (isOpen_univ.prod isOpen_Ioo)
@[simp] theorem wjE (G : adL S)
    (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (ε : ℝ) (k : ℕ) (z : e8) :
    G.evn hzero Φ ε k z = ((G.embedding k).toFun (0, Φ z)).2 := rfl
@[simp] theorem ae6H (G : adL S)
    (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (ε : ℝ) (k : ℕ) (x : (S.carrier (G.subsequence k)).carrier) :
    (G.evn hzero Φ ε k).symm x =
      Φ.symm ((G.embedding k).inverse (0, x)).2 := rfl
theorem wjF (G : adL S)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (ε : ℝ) :
    ∀ᶠ k in atTop, Φ '' (univ ×ˢ Icc (-ε⁻¹) ε⁻¹) ⊆ G.exhaustion k := by
  have hcompact : Qe (univ ×ˢ Icc (-ε⁻¹) ε⁻¹ : Set e8) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨j, hj⟩ := G.aoZ (hcompact.image Φ.continuous)
  exact (eventually_ge_atTop j).mono fun k hk => hj.trans (G.auQ hk)
theorem jLz (G : adL S)
    (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      let e := G.evn hzero Φ ε k
      e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ ∧
      Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e
        (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
      Qk (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target ∧
      e '' (univ ×ˢ ({0} : Set ℝ)) ⊆ e.target := by
  filter_upwards [G.wjF Φ ε] with k hk
  let e := G.evn hzero Φ ε k
  have hsub : univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ ⊆ Φ ⁻¹' G.exhaustion k := by
    intro z hz
    exact hk (mem_image_of_mem Φ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)
  have hsource : e.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := by
    change (univ ∩ Φ ⁻¹' G.exhaustion k) ∩ (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) = _
    rw [univ_inter, inter_eq_right.mpr hsub]
  refine ⟨hsource, ?_, ?_, ?_⟩
  · intro z hz
    exact (((G.embedding k).aVQ (G.ae9 k)
      hzero (hsub hz)).comp z (Φ.contMDiff z)).contMDiffWithinAt
  · intro x hx
    have hxe := e.map_target hx
    rw [hsource] at hxe
    have yQ := (G.embedding k).cBx
      (G.ae9 k) hzero (hsub hxe)
    have heq : ((G.embedding k).toFun (0, Φ (e.symm x))).2 = x := e.right_inv hx
    rw [heq] at yQ
    exact ((Φ.symm.contMDiff _).comp x yQ).contMDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
theorem wjG (G : adL S)
    (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (ε : ℝ) (k : ℕ) (q : aZ) (hq : Φ (q, 0) = G.m4.base) :
    G.evn hzero Φ ε k (q, 0) = (S.flow (G.subsequence k)).base := by
  rw [wjE, hq, G.ay7]
end adL
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace PoincareMT
theorem fgM
    {E : Type*} [Ql E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (A : MultilinearMap ℝ (fun _ : σ => E) ℝ)
    (b : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : (∑ i : σ → ι, ∑ j : σ → ι,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (fun r => b (i r)) * A (fun r => b (j r))) ≤ δ ^ 2)
    (v : σ → E) : |A v| ≤ δ * ∏ r, ‖v r‖ := by
  classical
  let c := stdOrthonormalBasis ℝ E
  have hsum : (∑ a : σ → Fin (Module.finrank ℝ E),
      (A (fun r => c (a r))) ^ 2) ≤ δ ^ 2 := by
    have heq := e9h A A b c
    simp only [← sq, ← mul_assoc] at heq
    rw [heq]
    exact hA
  have yT : Real.sqrt (∑ a : σ → Fin (Module.finrank ℝ E),
      (A (fun r => c (a r))) ^ 2) ≤ δ :=
    (Real.sqrt_le_iff).mpr ⟨hδ, hsum⟩
  exact (fFe A c v).trans
    (mul_le_mul_of_nonneg_right yT (Finset.prod_nonneg fun _ _ => norm_nonneg _))
def gDu
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin 2 => E) ℝ where
  toFun v := A (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    fin_cases i <;> simp
theorem pfN
    {E : Type*} [Ql E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ E)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : (∑ i : Fin 2 → ι, ∑ j : Fin 2 → ι,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (b (i 0)) (b (i 1)) * A (b (j 0)) (b (j 1))) ≤ δ ^ 2)
    (v : E) : |A v v| ≤ δ * inner ℝ v v := by
  have h := fgM
    (gDu A) b hδ hA (fun _ => v)
  simpa [gDu, Fin.prod_univ_succ,
    real_inner_self_eq_norm_sq, pow_two] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
def c2f {n : ℕ} {C : ℕ → d5.{0} n}
    {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (G : al3 (fun k => C (σ k))
      (fun k => g (σ k)) (fun k => p (σ k)) T) :
    al3 C g p T where
  f9 := G.f9
  m4 := G.m4
  base := G.base
  subsequence := σ ∘ G.subsequence
  ahP := hσ.comp G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  aWt := G.aWt
  aM9 := G.aM9
  aR6 := G.aR6
  embedding := G.embedding
  bCJ := G.bCJ
  aRj := G.aRj
  a1H := G.a1H
  ay7 := G.ay7
  b12 := G.b12
  aWC := G.aWC
noncomputable def window {n : ℕ} {C : ℕ → d5.{0} n}
    {J : ℕ → Set ℝ} (F : ∀ k, bY n (C k).carrier (J k))
    {p : ∀ k, (C k).carrier} {T a b : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hab : a < b) (hb : b ≤ T) (N : ℕ)
    (hsub : ∀ k, Ioo a b ⊆ J (G.subsequence (k + N))) :
    adL
      (eyR (fun k => C (G.subsequence k))
        (fun k => F (G.subsequence k)) (fun k => p (G.subsequence k)) N hsub hab) := by
  let L := G.f9
  let B := L.beo G.m4 G.base (fun _ ht => ht.2.trans_le hb) hab
  let S := eyR (fun k => C (G.subsequence k))
    (fun k => F (G.subsequence k)) (fun k => p (G.subsequence k)) N hsub hab
  have hmono : Monotone G.exhaustion :=
    monotone_nat_of_le_succ G.aM9
  have hopen (k : ℕ) : Topology.IsOpenEmbedding
      (fun x : G.exhaustion k => G.embedding (k + N) x) :=
    (G.bCJ (k + N)).comp (Topology.IsOpenEmbedding.inclusion
      (hmono (by omega : k ≤ k + N))
      ((G.ae9 k).preimage continuous_subtype_val))
  have hsmooth (k : ℕ) : Jc (𝓡 n) (𝓡 n) ∞
      (G.embedding (k + N)) (G.exhaustion k) :=
    fun x => G.aRj (k + N)
      ⟨x, hmono (by omega : k ≤ k + N) x.property⟩
  refine {
    f9 := L
    m4 := B
    subsequence := id
    ahP := strictMono_id
    exhaustion := G.exhaustion
    ae9 := G.ae9
    bhm := G.bhm
    aWt := G.aWt
    aM9 := G.aM9
    aR6 := G.aR6
    embedding := fun k => aNa.cvw B (S.flow k)
      (G.ae9 k) (G.embedding (k + N)) (hopen k) (hsmooth k) (Ioo a b)
    a1H := G.a1H
    ay7 := fun k => congrArg (fun x => (0, x)) (G.ay7 (k + N))
    b12 := ?_
    aWC := ?_ }
  · intro j K I hK hKE hI hIT ε hε
    obtain ⟨M, hjM, hM⟩ := G.b12 j K I hK hKE hI
      (fun t ht => (hIT ht).2.trans_le hb) ε hε
    refine ⟨M, hjM, fun k hk => ?_⟩
    exact hM (k + N) (by omega)
  · intro q j r K hK hKE ε hε
    obtain ⟨M, hjM, hM⟩ := G.aWC q j r K hK
      (fun z hz => ⟨(hKE hz).1.2.trans_le hb, (hKE hz).2⟩) ε hε
    refine ⟨M, hjM, fun k hk => ?_⟩
    exact hM (k + N) (by omega)
end PoincareMT.al3
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem zoE
    (G : adL S)
    (q : G.f9.carrier) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qb G.f9.carrier := G.f9.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ k : ℕ in atTop, ∀ a b : Fin n,
      Qo ℝ ∞ (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) a b) p := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qg (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  obtain ⟨j, hj⟩ := G.aoZ
    (isCompact_singleton (x := (extChartAt (𝓡 n) q).symm p.2))
  filter_upwards [eventually_ge_atTop j] with k hk a b
  exact (G.embedding k).j0f (G.ae9 k)
    q a b p ht ⟨hp, G.auQ hk (hj (mem_singleton _))⟩
theorem gDx (G : adL S)
    (q : G.f9.carrier) (r : ℕ) (a b : Fin n)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qb G.f9.carrier := G.f9.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y =>
      G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
          a b (p.1, y)) p.2) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => G.f9.ahT q
        (fun t x v w => G.f9.aGK (G.m4.w9 t) x v w)
          a b (p.1, y)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r =>
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  have h := P.continuous.continuousAt.tendsto.comp
    (G.jZ5 q r a b p ht hp)
  have hlim : iteratedFDeriv ℝ r (fun y => G.f9.ahT q
      (fun t x v w => G.f9.aGK (G.m4.w9 t) x v w)
        a b (p.1, y)) p.2 = P (iteratedFDeriv ℝ r
          (G.f9.ahT q
            (fun t x v w => G.f9.aGK (G.m4.w9 t) x v w)
              a b) p) := by
    ext v
    exact Poincare.Analysis.bPq _
      (G.m4.eyJ q a b p ht hp) r v
  rw [← hlim] at h
  apply h.congr'
  filter_upwards [G.zoE q p ht hp] with k hk
  ext v
  exact (Poincare.Analysis.bPq _ (hk a b) r v).symm
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem RiemannianMetric.isPreconnected_ball
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    IsPreconnected (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply isPreconnected_of_forall p
  intro y hy
  obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  refine ⟨γ '' Icc (0 : ℝ) 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩,
    isPreconnected_Icc.image γ hγ.continuousOn⟩
  rintro _ ⟨s, hs, rfl⟩
  exact lt_of_le_of_lt
    ((Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hγ0 rfl hs.1).trans
      (Manifold.pathELength_mono le_rfl hs.2)) uj
namespace aNa
set_option backward.isDefEq.respectTransparency false in
theorem zm6
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D}
    {U V : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U)
    (hV : @IsOpen C.carrier C.topologicalSpace V)
    (hcompact : @IsCompact C.carrier C.topologicalSpace
      (@closure C.carrier C.topologicalSpace V))
    (hVU : @closure C.carrier C.topologicalSpace V ⊆ U)
    (hp : F.base ∈ V) {t A : ℝ} (ht : t ∈ Ioo T' T) (hA : 0 < A)
    (fq : ∀ x ∈ @frontier C.carrier C.topologicalSpace V,
      ENNReal.ofReal A ≤ (D.bck (G.w9 t)).edist
        (e.toFun (t, F.base)).2 (e.toFun (t, x)).2) :
    D.bXB (G.w9 t) (e.toFun (t, F.base)).2 A ⊆
      (fun x => (e.toFun (t, x)).2) '' V := by
  let : Qb C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qb D.carrier := D.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qg (𝓡 n) ∞ D.carrier := D.isManifold
  let : T2Space D.carrier := D.t2Space
  let f : C.carrier → D.carrier := fun x => (e.toFun (t, x)).2
  have hf : ∀ x ∈ U, Qs (𝓡 n) (𝓡 n) ∞ f x :=
    fun x hx => e.aVQ hU ht hx
  have hopen : IsOpen (f '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← Poincare.bVy
      (hf x (hVU (subset_closure hx)))
      (e.dcy hU ht (hVU (subset_closure hx)))]
    exact image_mem_map (hV.mem_nhds hx)
  have hclosed : IsClosed (f '' closure V) :=
    (hcompact.image_of_continuousOn
      (fun x hx => (hf x (hVU hx)).continuousAt.continuousWithinAt)).isClosed
  have hclosure : closure (f '' V) ⊆ f '' closure V :=
    closure_minimal (image_mono subset_closure) hclosed
  apply (G.w9 t).isPreconnected_ball (f F.base) A
    |>.subset_of_closure_inter_subset hopen
  · refine ⟨f F.base, ?_, mem_image_of_mem f hp⟩
    change (G.w9 t).edist (f F.base) (f F.base) < ENNReal.ofReal A
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hA
  · rintro y ⟨a3k, azk⟩
    obtain ⟨x, hx, rfl⟩ := hclosure a3k
    have hxV : x ∈ V := by
      by_contra hxV
      have cW : x ∈ frontier V := by
        rw [frontier, hV.interior_eq]
        exact ⟨hx, hxV⟩
      exact (not_lt_of_ge (fq x cW)) azk
    exact mem_image_of_mem f hxV
end aNa
namespace adL
theorem zm7
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (alQ : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      ∀ x ∈ @frontier G.f9.carrier G.f9.topologicalSpace
          (G.exhaustion j),
        ENNReal.ofReal A ≤
          ((S.carrier (G.subsequence k)).bck
            ((S.flow (G.subsequence k)).w9 0)).edist
              (S.flow (G.subsequence k)).base ((G.embedding k).toFun (0, x)).2) :
    ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  intro A hA
  obtain ⟨j, hj⟩ := alQ A hA
  obtain ⟨l, hl⟩ := G.aoZ (G.aWt j)
  refine ⟨j, ?_⟩
  filter_upwards [hj, eventually_ge_atTop l] with k hk hlk
  have hbound : ∀ x ∈ frontier (G.exhaustion j),
      ENNReal.ofReal A ≤
        ((S.carrier (G.subsequence k)).bck
          ((S.flow (G.subsequence k)).w9 0)).edist
            ((G.embedding k).toFun (0, G.m4.base)).2
            ((G.embedding k).toFun (0, x)).2 := by
    simpa only [G.ay7 k] using hk
  have hcover := (G.embedding k).zm6
    (G.ae9 k) (G.ae9 j) (G.aWt j)
    (hl.trans (G.auQ hlk)) (G.a1H j) hT hA hbound
  simpa only [G.ay7 k, anZ.azx, anZ.w9] using hcover
theorem mfM
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (alQ : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      ∀ x ∈ @frontier G.f9.carrier G.f9.topologicalSpace
          (G.exhaustion j),
        ENNReal.ofReal A ≤
          ((S.carrier (G.subsequence k)).bck
            ((S.flow (G.subsequence k)).w9 0)).edist
              (S.flow (G.subsequence k)).base ((G.embedding k).toFun (0, x)).2) :
    G.f9.aio (G.m4.w9 0) :=
  G.zm8 hT
    (G.zm7 hT alQ)
end adL
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
  (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
  [∀ i, Nonempty (Piece U i)] (O : avO (fun i => Piece U i))
theorem znq (i : ι) :
    ⇑(a9K U hU O i).symm = aeT U hU (O.include i) := rfl
theorem znr (q : Quotient O.setoid) :
    letI := atE U hU O
    ∃ i, chartAt (Qa ℝ (Fin n)) q = a9K U hU O i := by
  let := atE U hU O
  have h := chart_mem_atlas (Qa ℝ (Fin n)) q
  change ∃ i, a9K U hU O i = chartAt (Qa ℝ (Fin n)) q at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩
theorem jBl (q : Quotient O.setoid) :
    letI := atE U hU O
    ∃ i, extChartAt (𝓡 n) q = (a9K U hU O i).toPartialEquiv ∧
      (extChartAt (𝓡 n) q).target = U i ∧
      ⇑(extChartAt (𝓡 n) q).symm = aeT U hU (O.include i) := by
  let := atE U hU O
  obtain ⟨i, hi⟩ := znr U hU O q
  have he : extChartAt (𝓡 n) q = (a9K U hU O i).toPartialEquiv := by
    simp only [extChartAt, hi, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
  refine ⟨i, he, ?_, ?_⟩
  · rw [he]
    exact dju U hU O i
  · rw [he]
    exact znq U hU O i
theorem zns {M : Type*}
    (f : Quotient O.setoid → M) (i : ι) :
    f ∘ aeT U hU (O.include i) =
      aeT U hU (f ∘ O.include i) := rfl
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem znt
    (q : Quotient O.setoid) (i : ι)
    (hi : letI := atE U hU O
      ⇑(extChartAt (𝓡 n) q).symm = aeT U hU (O.include i))
    (g : ℝ → RiemannianMetric n M) (f : ℝ → Quotient O.setoid → M) :
    letI := atE U hU O
    (fun z : ℝ × Qa ℝ (Fin n) =>
      (g z.1).c7 (f z.1 ∘ (extChartAt (𝓡 n) q).symm) z.2) =
    (fun z : ℝ × Qa ℝ (Fin n) =>
      (g z.1).c7
        (aeT U hU (f z.1 ∘ O.include i)) z.2) := by
  let := atE U hU O
  simp only [hi, zns U hU O]
theorem p7W
    (q : Quotient O.setoid) (i : ι)
    (hi : letI := atE U hU O
      ⇑(extChartAt (𝓡 n) q).symm = aeT U hU (O.include i))
    (g : ℝ → RiemannianMetric n M) (f : ℝ → Quotient O.setoid → M) (m : ℕ) :
    letI := atE U hU O
    iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
      (g z.1).c7 (f z.1 ∘ (extChartAt (𝓡 n) q).symm) z.2) =
    iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
      (g z.1).c7
        (aeT U hU (f z.1 ∘ O.include i)) z.2) := by
  let := atE U hU O
  rw [znt U hU O q i hi g f]
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, Qw (X i)]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
noncomputable def dGv : Quotient O.setoid → Quotient O.setoid → ℝ :=
  Quotient.lift₂ (fun a b : Σ i, X i => D a.1 b.1 (a.2, b.2)) (by
    intro a b a' b' ha hb
    have hab := (hrel a.1 a'.1 a.2 a'.2).mp ha
    have hbb := (hrel b.1 b'.1 b.2 b'.2).mp hb
    exact (mnC hD a.2 hbb).trans
      ((comm hD _ _ _ _).trans ((mnC hD b'.2 hab).trans
        (comm hD _ _ _ _))))
@[simp] theorem aft9 (i j : ι) (x : X i) (y : X j) :
    dGv hD O hrel (O.include i x) (O.include j y) = D i j (x, y) := rfl
theorem qkC (q : Quotient O.setoid) :
    dGv hD O hrel q q = 0 := by
  induction q using Quotient.inductionOn with
  | h a => exact self hD a.1 a.2
theorem znM (q r : Quotient O.setoid) :
    dGv hD O hrel q r = dGv hD O hrel r q := by
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b => exact comm hD a.1 b.1 a.2 b.2
theorem znN (q r s : Quotient O.setoid) :
    dGv hD O hrel q s ≤
      dGv hD O hrel q r + dGv hD O hrel r s := by
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      induction s using Quotient.inductionOn with
      | h c => exact triangle hD a.1 b.1 c.1 a.2 b.2 c.2
theorem znO (q r : Quotient O.setoid) :
    dGv hD O hrel q r = 0 ↔ q = r := by
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      exact ⟨fun h => Quotient.sound ((hrel a.1 b.1 a.2 b.2).mpr h),
        fun h => (hrel a.1 b.1 a.2 b.2).mp (Quotient.exact h)⟩
theorem znP (q : Quotient O.setoid) :
    Ja (dGv hD O hrel q) := by
  induction q using Quotient.inductionOn with
  | h a => exact (drI hD O hrel a.2).continuous
include hD hrel in
theorem znQ
    (L : ι → ℝ≥0) (he : ∀ k i, Qy (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {i j : ι} {x : X i} {y : X j} {r : ℝ} (hr : 0 < r)
    (hK : Qe (closedBall x r)) (hd : D i j (x, y) < c i * r) :
    O.include j y ∈ O.include i '' closedBall x r := by
  have himage : ∀ᶠ k in atTop, e k j y ∈ e k i '' closedBall x r := by
    filter_upwards [(hD i j x y).eventually (gt_mem_nhds hd)] with k hk
    apply image_mono ball_subset_closedBall
    apply j4r (hopen k i) hr hK
      (fun z => jG k i z x) (hconn k _ _) (hc i)
    simpa only [mem_ball, dist_comm] using hk
  obtain ⟨z, hz, hzero⟩ := mnz hD L he hK
    ⟨x, mem_closedBall_self hr.le⟩ himage
  exact ⟨z, hz, (Quotient.sound ((hrel j i y z).mpr hzero)).symm⟩
theorem znR
    [∀ i, Qv (X i)]
    (L : ι → ℝ≥0) (he : ∀ k i, Qy (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (S : Set (Quotient O.setoid)) :
    IsOpen S ↔ ∀ q ∈ S, ∃ ε > 0, ∀ z,
      dGv hD O hrel q z < ε → z ∈ S := by
  constructor
  · intro hS q hq
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp
        (hS.preimage (O.buM a.1).continuous) a.2 hq
      obtain ⟨R, hR, hK⟩ := exists_isCompact_closedBall a.2
      let s := min r R / 2
      have hs : 0 < s := half_pos (lt_min hr hR)
      have hsr : s < r := lt_of_lt_of_le (half_lt_self (lt_min hr hR)) (min_le_left _ _)
      have hsR : s ≤ R := (half_le_self (le_of_lt (lt_min hr hR))).trans (min_le_right _ _)
      refine ⟨c a.1 * s, mul_pos (hc a.1) hs, ?_⟩
      intro z hz
      induction z using Quotient.inductionOn with
      | h b =>
        obtain ⟨x, hx, heq⟩ := znQ hD O hrel L he
          c hc jG hopen hconn hs
          (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hsR)) hz
        change O.include b.1 b.2 ∈ S
        rw [← heq]
        exact hrS (lt_of_le_of_lt hx hsr)
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨ε, hε, hsub⟩ := h q hq
    have hball : {z | dGv hD O hrel q z < ε} ∈ 𝓝 q :=
      (isOpen_lt (znP hD O hrel q) continuous_const).mem_nhds
        (by simpa only [mem_ofPred_eq, qkC] using hε)
    exact mem_of_superset hball hsub
@[instance_reducible] noncomputable def znS
    [∀ i, Qv (X i)]
    (L : ι → ℝ≥0) (he : ∀ k i, Qy (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r)) :
    Qw (Quotient O.setoid) :=
  MetricSpace.ofDistTopology (dGv hD O hrel)
    (qkC hD O hrel) (znM hD O hrel)
    (znN hD O hrel)
    (znR hD O hrel L he c hc jG hopen hconn)
    (fun q r => (znO hD O hrel q r).mp)
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
theorem gxE
    (apT : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (i : ι) (hsmooth : Qq ℝ ∞ B (U i))
    (hsymm : ∀ k x, x ∈ U i → ∀ v w, apT k x v w = apT k x w v)
    (hconv : ∀ x, x ∈ U i → ∀ v w,
      Tendsto (fun k => apT k x v w) atTop (𝓝 (B x v w)))
    (jG : ∀ x, x ∈ U i → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ v, c * ‖v‖ ^ 2 ≤ apT k x v v) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ g : a7w U hU i, ∀ (x : Piece U i) v w, g.inner x v w = B x v w := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  apply RiemannianMetric.kOi (M := Piece U i)
    (fun _ _ => rfl) (fun k x => apT k x) (fun x => B x) ?_
    (fun k x => hsymm k x x.property) (fun x => hconv x x.property)
    (fun x => jG x x.property)
  intro x
  exact ((hsmooth x x.property).contDiffAt ((hU i).mem_nhds x.property)).contMDiffAt.comp x
    (contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞) (hU i).isOpenEmbedding_subtypeVal x)
variable {M : ℕ → Type*} [∀ k, Qw (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, Qy (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth in
theorem jBk
    (g : ∀ k, RiemannianMetric n (M k))
    (B : ι → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, TendstoLocallyUniformlyOn
      (fun k => (g k).c7 (aeT U hU (e k i)))
      (B i) atTop (U i))
    (aHj : ∀ i, Qq ℝ ∞ (B i) (U i))
    (daA : ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤
        (g k).c7 (aeT U hU (e k i)) x v v)
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x)))) :
    letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, Qv (Piece U i) := fun i => (hU i).locallyCompactSpace
    ∃ ayB : ∀ i, a7w U hU i,
      (∀ i (x : Piece U i) v w, (ayB i).inner x v w = B i x v w) ∧
      bK7 U hU (a7W hD L he c hc jG hopen hconn) ayB := by
  let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Qv (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hex : ∀ i, ∃ ayB : a7w U hU i,
      ∀ (x : Piece U i) v w, ayB.inner x v w = B i x v w := by
    intro i
    apply gxE U hU
      (fun k => (g k).c7 (aeT U hU (e k i)))
      (B i) i (aHj i) ?_ ?_ (daA i)
    · intro k x hx v w
      exact (g k).symm _ _ _
    · intro x hx v w
      exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
          ((hB i).tendsto_at hx))
  choose ayB qkw using hex
  refine ⟨ayB, qkw, ?_⟩
  have hs := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
  intro i j x hx v w
  have hm := znn U hU hD L he c hc jG hopen hconn hsmooth
    g B hB (fun i => (aHj i).continuousOn) i j (hbound i j)
    x (mem_image_of_mem Subtype.val hx) v w
  have ht := (hs i j).contMDiffAt
    (((a7W hD L he c hc jG hopen hconn).transition i j).open_source.mem_nhds hx)
  have hd := pGm U hU x (ht.mdifferentiableAt (by simp))
  simp only [qkw, hd]
  change B i x v w = B j (transition (fun i j => D i j) i j x)
    (fderiv ℝ (azr U hU (transition (fun i j => D i j) i j)) x v)
    (fderiv ℝ (azr U hU (transition (fun i j => D i j) i j)) x w)
  simpa only [dBD] using hm.symm
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hs : buN U hU O)
theorem znh
    [T2Space (Quotient O.setoid)]
    (g : ∀ i, ℝ → a7w U hU i)
    (hg : ∀ t, bK7 U hU O (fun i => g i t))
    {J : Set ℝ} :
    letI := atE U hU O
    letI := aQU U hU O hs
    letI : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    (∀ i, ContinuousOn (Y := Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun p : ℝ × Piece U i => ((g i p.1).inner p.2 :
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))
      (J ×ˢ univ)) →
    ∀ A : ℕ → ℝ → (x : Quotient O.setoid) → Qc (𝓡 n) x →L[ℝ]
        Qc (𝓡 n) x →L[ℝ] ℝ,
    (∀ i I C, Qe I → I ⊆ J → Qe C → Qp
      (fun k (p : ℝ × Piece U i) =>
        let B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
          A k p.1 (O.include i p.2)
        let D : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
          mfderiv (𝓡 n) (𝓡 n) (O.include i) p.2
        B.bilinearComp D D)
      (fun p => (g i p.1).inner p.2) atTop (I ×ˢ C)) →
    ∀ K I, Qe K → Qe I → I ⊆ J → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ t ∈ I, ∀ x ∈ K, ∀ v w : Qc (𝓡 n) x,
        Real.sqrt ((bof U hU O hs (fun i => g i t) (hg t)).inner x v v) ≤ 1 →
        Real.sqrt ((bof U hU O hs (fun i => g i t) (hg t)).inner x w w) ≤ 1 →
        |A k t x v w -
          (bof U hU O hs (fun i => g i t) (hg t)).inner x v w| < ε := by
  let := atE U hU O
  let := aQU U hU O hs
  let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Qv (Piece U i) := fun i => (hU i).locallyCompactSpace
  intro hcont A hconv K I hK hI hIJ ε hε
  classical
  obtain ⟨s, C, hC, hcover⟩ := gD0 O hK hK.isClosed
  have hlocal (a : Σ i, Piece U i) (ha : a ∈ s) :
      ∀ᶠ k in atTop, ∀ p ∈ I ×ˢ C a, ∀ v w : Qa ℝ (Fin n),
        (g a.1 p.1).inner p.2 v v ≤ 1 → (g a.1 p.1).inner p.2 w w ≤ 1 →
        |A k p.1 (O.include a.1 p.2)
            (mfderiv (𝓡 n) (𝓡 n) (O.include a.1) p.2 v)
            (mfderiv (𝓡 n) (𝓡 n) (O.include a.1) p.2 w) -
          (g a.1 p.1).inner p.2 v w| < ε := by
    apply nYm (hI.prod (hC a ha))
      ((hcont a.1).mono (prod_mono hIJ (subset_univ _)))
      (fun p _ v hv => (g a.1 p.1).pos p.2 v hv)
      (hconv a.1 I (C a) hI hIJ (hC a ha)) hε
  filter_upwards [s.eventually_all.mpr hlocal] with k hk t ht x hx v w hv hw
  rw [← hcover] at hx
  obtain ⟨a, ha, y, hy, rfl⟩ := by
    simpa only [mem_iUnion, exists_prop, mem_image] using hx
  let L := (cxX U hU O hs a.1).mfderivToContinuousLinearEquiv
    (by simp) y
  obtain ⟨v', hv'⟩ := L.surjective v
  obtain ⟨w', hw'⟩ := L.surjective w
  change mfderiv (𝓡 n) (𝓡 n) (O.include a.1) y v' = v at hv'
  change mfderiv (𝓡 n) (𝓡 n) (O.include a.1) y w' = w at hw'
  subst v w
  have hpull := faR U hU O hs (fun i => g i t) (hg t) a.1 y
  have hvv : (g a.1 t).inner y v' v' ≤ 1 := by
    rw [← hpull v' v'] at hv
    exact Real.sqrt_le_one.mp hv
  have hww : (g a.1 t).inner y w' w' ≤ 1 := by
    rw [← hpull w' w'] at hw
    exact Real.sqrt_le_one.mp hw
  simpa only [ContinuousLinearMap.bilinearComp_apply, ← hpull v' w'] using
    hk a ha (t, y) ⟨ht, hy⟩ v' w' hvv hww
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem znT
    {Y : Type*} [Qw Y] {N : ℕ → Type*} [∀ k, Qw (N k)]
    {f : ∀ k, Y → N k} {L : ℝ≥0} (hf : ∀ k, Qy L (f k))
    {a : ℕ → Y → Y} {K : Set Y} (ha : Qp a id atTop K) :
    Qp (fun k x => dist (f k (a k x)) (f k x)) (fun _ => 0) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha (ε / ((L : ℝ) + 1))
    (by positivity)] with k hk x hx
  have cQ : ((L : ℝ) + 1) * dist (a k x) x < ε := by
    have h := hk x hx
    rw [id_eq, dist_comm] at h
    simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp h
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
  exact ((hf k).dist_le_mul _ _).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ L + 1)
      dist_nonneg).trans_lt cQ)
variable {ι : Type*} {X : ι → Type*} [∀ i, Qw (X i)]
    [∀ i, WeaklyLocallyCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    {F : ∀ k, Quotient O.setoid → M k}
    (akM : ∀ i K, Qe K → Qp
      (fun k x => dist (F k (O.include i x)) (e k i x)) (fun _ => 0) atTop K)
include hD hrel in
omit [∀ i, WeaklyLocallyCompactSpace (X i)] in
theorem znU
    {α : Type*} (s : Finset α) (a : α → ι)
    (C : ∀ b, Set (X (a b))) (hC : ∀ b ∈ s, Qe (C b))
    (hF : ∀ b ∈ s, Qp
      (fun k x => dist (F k (O.include (a b) x)) (e k (a b) x)) (fun _ => 0) atTop (C b))
    {i₀ : ι} {K : Set (X i₀)} (hK : Qe K)
    (hcover : O.include i₀ '' K ⊆ ⋃ b ∈ s, O.include (a b) '' C b) :
    Qp (fun k x => dist (F k (O.include i₀ x)) (e k i₀ x))
      (fun _ => 0) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have yJ := s.eventually_all.mpr (fun i hi =>
    Metric.tendstoUniformlyOn_iff.mp (hF i hi) (ε / 2) (by positivity))
  have hdist := s.eventually_all.mpr (fun i hi =>
    ips hD (C i ×ˢ K) ((hC i hi).prod hK)
      (show 0 < ε / 2 by positivity))
  filter_upwards [yJ, hdist] with k hkF hkD x hx
  obtain ⟨i, hi, y, hy, heq⟩ := by
    simpa only [mem_iUnion, exists_prop, mem_image] using hcover (mem_image_of_mem _ hx)
  have hzero : D (a i) i₀ (y, x) = 0 :=
    (hrel (a i) i₀ y x).mp (Quotient.exact heq)
  have hd : dist (e k (a i) y) (e k i₀ x) < ε / 2 := by
    simpa only [hzero, sub_zero, abs_of_nonneg dist_nonneg]
      using hkD i hi (y, x) ⟨hy, hx⟩
  have hf : dist (F k (O.include (a i) y)) (e k (a i) y) < ε / 2 := by
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      using hkF i hi y hy
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
  calc
    _ = dist (F k (O.include (a i) y)) (e k i₀ x) := by rw [heq]
    _ ≤ dist (F k (O.include (a i) y)) (e k (a i) y) + dist (e k (a i) y) (e k i₀ x) :=
      dist_triangle _ _ _
    _ < ε := by linarith
include hD akM in
theorem znV
    {i₀ : ι} (p : X i₀) {Q : Set (Quotient O.setoid)}
    (hQ : Qe Q) (hQc : IsClosed Q) :
    Qp (fun k q => dist (e k i₀ p) (F k q))
      (drI (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at
        (mem_univ (x, y))) O hrel p) atTop Q := by
  obtain ⟨s, K, hK, hcover⟩ := gD0 O hQ hQc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have yJ := s.eventually_all.mpr (fun a ha =>
    Metric.tendstoUniformlyOn_iff.mp (akM a.1 (K a) (hK a ha))
      (ε / 2) (by positivity))
  filter_upwards [znl hD p s K hK
      (show 0 < ε / 2 by positivity), yJ] with k hkD hkF q hq
  obtain ⟨a, ha, x, hx, rfl⟩ := by
    simpa only [← hcover, mem_iUnion, exists_prop, mem_image] using hq
  have hd : dist (D i₀ a.1 (p, x)) (dist (e k i₀ p) (e k a.1 x)) < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hkD a ha x hx
  have hf : dist (F k (O.include a.1 x)) (e k a.1 x) < ε / 2 := by
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      using hkF a ha x hx
  change dist (D i₀ a.1 (p, x)) (dist (e k i₀ p) (F k (O.include a.1 x))) < ε
  calc
    _ ≤ dist (D i₀ a.1 (p, x)) (dist (e k i₀ p) (e k a.1 x)) +
        dist (dist (e k i₀ p) (e k a.1 x))
          (dist (e k i₀ p) (F k (O.include a.1 x))) := dist_triangle _ _ _
    _ ≤ dist (D i₀ a.1 (p, x)) (dist (e k i₀ p) (e k a.1 x)) +
        dist (F k (O.include a.1 x)) (e k a.1 x) := by
      gcongr
      simpa only [dist_self, zero_add, dist_comm] using
        dist_dist_dist_le (e k i₀ p) (e k a.1 x) (e k i₀ p) (F k (O.include a.1 x))
    _ < ε := by linarith
include hD akM in
theorem znW
    {i₀ : ι} (p : X i₀) (V : ℕ → Set (Quotient O.setoid))
    (hcompact : ∀ j, Qe (frontier (V j)))
    (aao : ∀ j q, q ∈ frontier (V j) →
      drI (fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at
        (mem_univ (x, y))) O hrel p q = (j : ℝ) + 1) :
    ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop, ∀ q ∈ frontier (V j),
      ENNReal.ofReal A ≤ edist (e k i₀ p) (F k q) := by
  intro A _
  obtain ⟨j, hj⟩ := exists_nat_gt A
  have hconv := znV
    hD O hrel akM p (hcompact j) isClosed_frontier
  refine ⟨j, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one] with k hk q hq
  have hdist := hk q hq
  rw [aao j q hq, Real.dist_eq] at hdist
  have hA : A ≤ dist (e k i₀ p) (F k q) := by
    have := (abs_lt.mp hdist).2
    linarith
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hA
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {i : ι} {e : ∀ k, Piece U i → M k}
    {f : ∀ k, Qa ℝ (Fin n) → M k}
    {L : ℝ≥0} (he : ∀ k, Qy L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (hopen : ∀ k, Topology.IsOpenEmbedding (e k))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (akM : ∀ C, Qe C → Qp
      (fun k (x : Piece U i) => dist (f k x) (e k x)) (fun _ => 0) atTop C)
    (bmT : ∀ x ∈ U i, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U i ∧
      ∀ᶠ k in atTop, Qk (𝓡 n) (𝓡 n) ∞ (f k) V)
include hU he hc jG hopen hconn akM bmT in
theorem qkE
    {x : Qa ℝ (Fin n)} (hx : x ∈ U i) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U i ∧
      ∀ᶠ k in atTop, ∀ y ∈ W,
        Qs (𝓡 n) (𝓡 n) ∞ (f k) y ∧ f k y ∈ range (e k) := by
  let : Qv (Piece U i) := (hU i).locallyCompactSpace
  obtain ⟨V, hV, hxV, hVU, bhe⟩ := bmT x hx
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.mpr hxV)
  have hKr : K ⊆ range (Subtype.val : Piece U i → Qa ℝ (Fin n)) := by
    intro y hy
    exact ⟨⟨y, hVU (hKV hy)⟩, rfl⟩
  have hKi := (hU i).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK hKr
  have hmem := llR he hc jG hopen
    hconn hKi (akM _ hKi)
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton x),
    interior_subset.trans (hKV.trans hVU), ?_⟩
  filter_upwards [bhe, hmem] with k hks hkm y hy
  exact ⟨hks.contMDiffAt (hV.mem_nhds (hKV (interior_subset hy))),
    hkm ⟨y, hVU (hKV (interior_subset hy))⟩ (show y ∈ K from interior_subset hy)⟩
include he hc jG hopen hconn akM bmT in
theorem zoc
    (hsmooth : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ∀ k, RiemannianMetric n (M k))
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qq ℝ ∞ B (U i))
    (bfW : ∀ m K, Qe K → K ⊆ U i → Qp
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (aeT U hU (e k))))
      (iteratedFDeriv ℝ m B) atTop K)
    (bDe : ∀ m K, Qe K → K ⊆ U i → Qp
      (fun k => iteratedFDeriv ℝ m (fun y => (Function.invFun (e k) (f k y)).val))
      (iteratedFDeriv ℝ m id) atTop K) :
    ∀ m K, Qe K → K ⊆ U i → Qp
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (f k)))
      (iteratedFDeriv ℝ m B) atTop K := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let a := fun k (y : Qa ℝ (Fin n)) => (Function.invFun (e k) (f k y)).val
  have hlocal := fun x hx => qkE U hU
    he hc jG hopen hconn akM bmT (x := x) hx
  have cC4 : ∀ x ∈ U i, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qq ℝ ∞ (a k) W := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := hlocal x hx
    refine ⟨W, hW, hxW, hs.mono fun k hk y hy => ?_⟩
    exact (jBn U hU (hsmooth k) (hopen k).injective
      (hopen k).isOpen_range (hk y hy).1 (hk y hy).2).contDiffWithinAt
  have bfK : ∀ x ∈ U i, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qq ℝ ∞
        ((g k).c7 (aeT U hU (e k))) W := by
    intro x hx
    refine ⟨U i, hU i, hx, Eventually.of_forall fun k y hy => ?_⟩
    exact ((g k).aii
      ((caY U hU (hsmooth k).contMDiff).contMDiffAt
        ((hU i).mem_nhds hy))).contDiffWithinAt
  obtain ⟨_, b0y⟩ := jME (hU i) (hU i)
    hB contDiff_id.contDiffOn (fun _ hx => hx) bfK cC4 bfW bDe
  have lIU : ∀ m K, Qe K → K ⊆ U i → Qp
      (fun k => iteratedFDeriv ℝ m (fun y =>
        ((g k).c7 (aeT U hU (e k)) (a k y)).bilinearComp
          (fderiv ℝ (a k) y) (fderiv ℝ (a k) y))) (iteratedFDeriv ℝ m B) atTop K := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.bilinearComp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_flip] using b0y
  intro m K hK hKU
  apply jMF (hU i) ?_ m hK hKU
  intro x hx
  obtain ⟨W, hW, hxW, hWU, hs⟩ := hlocal x hx
  refine ⟨W, hW, hxW, hWU,
    (fun k y => ((g k).c7 (aeT U hU (e k)) (a k y)).bilinearComp
      (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)), B, ?_, fun _ _ => rfl, ?_⟩
  · filter_upwards [hs] with k hk y hy
    exact (qkF U hU (g k) (hsmooth k)
      (hopen k).injective (hopen k).isOpen_range (hk y hy).1 (hk y hy).2).symm
  · intro l C hC hCW
    exact lIU l C hC (hCW.trans hWU)
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.adN
theorem zn6
    {Q Y : Type*} [Qw Q] [Qb Y]
    {M : ℕ → Type*} [∀ k, Qw (M k)]
    {q : Y → Q} (hq : Ja q)
    {A A' V : Set Q} {C : Set Y}
    (hA : Qe A) (hC : Qe C)
    (hAA' : A ⊆ interior A') (ezi : A' ⊆ V)
    {F : ∀ k, Q → M k} {g : ∀ k, Y → M k}
    (hinj : ∀ᶠ k in atTop, InjOn (F k) V)
    (hconv : Qp
      (fun k (z : Q × Y) => dist (F k z.1) (g k z.2))
      (fun z => dist z.1 (q z.2)) atTop (A ×ˢ C))
    (hagree : ∀ᶠ k in atTop, ∀ y ∈ C, q y ∈ A' → g k y = F k (q y)) :
    ∀ᶠ k in atTop, ∀ p ∈ A, ∀ y ∈ C, F k p = g k y ↔ p = q y := by
  have hzero : ∀ z ∈ A ×ˢ C, dist z.1 (q z.2) = 0 →
      z ∈ (univ : Set Q) ×ˢ (q ⁻¹' interior A') := by
    intro z hz heq
    refine ⟨mem_univ _, ?_⟩
    change q z.2 ∈ interior A'
    exact (dist_eq_zero.mp heq) ▸ hAA' hz.1
  have biL := zn2 (hA.prod hC)
    (isOpen_univ.prod (isOpen_interior.preimage hq))
    (continuous_fst.dist (hq.comp continuous_snd)).continuousOn hconv hzero
  filter_upwards [biL, hinj, hagree] with k hk hi ha p hp y hy
  constructor
  · intro heq
    have iGd : q y ∈ A' := interior_subset
      (hk (p, y) ⟨hp, hy⟩ (by simp only [heq, dist_self])).2
    exact hi (ezi (interior_subset (hAA' hp))) (ezi iGd)
      (heq.trans (ha y hy iGd))
  · intro heq
    subst p
    exact (ha y hy (interior_subset (hAA' hp))).symm
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
theorem mdz
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in Filter.atTop,
      ∀ s ∈ Set.Ioo T' T, ∀ t ∈ Set.Ioo T' T,
        (H.sequence.flow k).awj s A ⊆ (H.sequence.flow k).awj t B := by
  obtain ⟨K, hK, kq⟩ := H.cmZ A hA
  let L : ℝ := (n : ℝ) ^ 3 * K
  have hL : 0 ≤ L := mul_nonneg (by positivity) hK
  refine ⟨Real.exp (L * (T - T')) * A, mul_pos (Real.exp_pos _) hA, ?_⟩
  filter_upwards [kq] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : Qb C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  intro s hs t ht
  have m5 : ∀ τ ∈ Set.Ioo T' T, ∀ x ∈ F.awj s A,
      ∀ v : C.tangent x,
        |(F.flow.connection τ).e4 x v v| ≤ L * (F.flow.metric τ).inner x v v := by
    intro τ hτ x hx v
    have hQ : 0 ≤ (F.flow.metric τ).inner x v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact ((F.flow.metric τ).pos x v hv).le
    have hnorm := (F.flow.connection τ).bxt x v
    have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk s hs τ hτ x hx) (by positivity)) hQ)
  have hball := F.flow.d7o (convex_Ioo T' T)
    (Set.Subset.refl _) F.base A L hs ht m5
  have htime : |t - s| ≤ T - T' := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  intro x hx
  have hx' := hball hx
  exact hx'.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hL)) hA.le))
theorem mdy
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ k in Filter.atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : Qb C.carrier := C.topologicalSpace
      ∀ t ∈ Set.Ioo T' T, Qe (closure (F.awj t A)) := by
  obtain ⟨B, hB, aor⟩ := H.mdz A hA
  filter_upwards [aor, H.dpo B hB] with k hk hcompact
  let C := H.sequence.carrier k
  let : Qb C.carrier := C.topologicalSpace
  change ∀ t ∈ Set.Ioo T' T, Qe (closure ((H.sequence.flow k).awj t A))
  intro t ht
  apply hcompact.of_isClosed_subset isClosed_closure
  exact closure_mono (hk t ht 0 ⟨H.aTF.1, H.aTF.2⟩)
end PoincareMT.axa
end
section
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.anZ
theorem jyC
    {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : C.aio (F.w9 0))
    (kq : ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 ≤ K ∧
      letI : Qb C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ s ∈ Set.Ioo T' T, ∀ t ∈ Set.Ioo T' T,
        ∀ x ∈ F.awj s A, (F.flow.connection t).iQ x ≤ K) :
    ∀ t ∈ Set.Ioo T' T, C.aio (F.w9 t) := by
  let : Qb C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let : T2Space C.carrier := C.t2Space
  intro t ht
  let d₀ := (C.bck (F.w9 0)).toPseudoEMetricSpace
  let d₁ := (C.bck (F.w9 t)).toPseudoEMetricSpace
  change @CompleteSpace C.carrier d₁.toUniformSpace
  apply Poincare.ibk d₀ d₁ F.base hcomplete
  · change @Continuous C.carrier C.carrier C.topologicalSpace C.topologicalSpace id
    exact continuous_id
  · exact fun x ↦ @Poincare.cOd C.carrier d₁
      (C.gwi (F.w9 t)) x F.base
  · intro R
    let r : ℝ := R + 1
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨K, _, hK⟩ := kq (3 * r) (by positivity)
    let L : ℝ := (n : ℝ) ^ 3 * K
    let A : ℝ := Real.exp (L * |0 - t|)
    refine ⟨Real.toNNReal A, fun x y hx hy ↦ ?_⟩
    have m5 : ∀ τ ∈ Set.Ioo T' T, ∀ z ∈ (F.flow.metric t).ball F.base (3 * r),
        ∀ v : C.tangent z,
          |(F.flow.connection τ).e4 z v v| ≤ L * (F.flow.metric τ).inner z v v := by
      intro τ hτ z hz v
      have hQ : 0 ≤ (F.flow.metric τ).inner z v v := by
        by_cases hv : v = 0
        · subst v; simp
        · exact ((F.flow.metric τ).pos z v hv).le
      have hnorm := (F.flow.connection τ).bxt z v
      have hdim : Module.finrank ℝ (Qc (𝓡 n) z) = n := finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK t ht τ hτ z hz) (by positivity)) hQ)
    have hR : (R : ℝ≥0∞) < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (by dsimp [r]; linarith)
    have hmem (z : C.carrier) (hz : d₁.edist z F.base ≤ R) :
        z ∈ (F.flow.metric t).ball F.base r := by
      change d₁.edist F.base z < ENNReal.ofReal r
      rw [d₁.edist_comm]
      exact hz.trans_lt hR
    have hdist := F.flow.er3 (convex_Ioo T' T)
      (Set.Subset.refl _) F.base r L hr ht hT m5 (hmem x hx) (hmem y hy)
    change (F.flow.metric 0).edist x y ≤ ENNReal.ofReal A *
      (F.flow.metric t).edist x y
    exact hdist
end PoincareMT.anZ
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uT0 (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) :
    2 * (∑ i : Fin (Module.finrank ℝ (Qc (𝓡 n) x)),
      (D.aaC D.v9 2 x
          ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v] -
        D.aaC D.v9 2 x
          ![g.orthonormalBasis x i, u, g.orthonormalBasis x i, v])) =
      D.bhf x u v := by
  classical
  let b := g.orthonormalBasis x
  let E := Qc (𝓡 n) x
  let H := D.aaC D.v9 2
  let R := D.e4
  let K := D.curvature
  let A := D.v9
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hA := (isSmoothCovariantTensor_ricciEvaluation D).1 x
  obtain ⟨P, hP⟩ := hA
  have hR (a c : E) : R x a c = P ![a, c] := by
    exact hP ![a, c]
  have uUR (a a' c : E) : R x (a + a') c = R x a c + R x a' c := by
    rw [hR, hR, hR]
    have h := P.map_update_add ![a, c] 0 a a'
    have hu : Function.update ![a, c] 0 (a + a') = ![a + a', c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₁ : Function.update ![a, c] 0 a = ![a, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₂ : Function.update ![a, c] 0 a' = ![a', c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    simpa only [hu, hu₁, hu₂] using h
  have oKn (r : ℝ) (a c : E) : R x (r • a) c = r * R x a c := by
    rw [hR, hR]
    have h := P.map_update_smul ![a, c] 0 r a
    have hu : Function.update ![a, c] 0 (r • a) = ![r • a, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₁ : Function.update ![a, c] 0 a = ![a, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    simpa only [hu, hu₁, smul_eq_mul] using h
  have uUS (a c c' : E) : R x a (c + c') = R x a c + R x a c' := by
    rw [hR, hR, hR]
    have h := P.map_update_add ![a, c] 1 c c'
    have hu : Function.update ![a, c] 1 (c + c') = ![a, c + c'] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₁ : Function.update ![a, c] 1 c = ![a, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₂ : Function.update ![a, c] 1 c' = ![a, c'] := by
      ext i
      fin_cases i <;> simp [Function.update]
    simpa only [hu, hu₁, hu₂] using h
  have oKo (r : ℝ) (a c : E) : R x a (r • c) = r * R x a c := by
    rw [hR, hR]
    have h := P.map_update_smul ![a, c] 1 r c
    have hu : Function.update ![a, c] 1 (r • c) = ![a, r • c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    have hu₁ : Function.update ![a, c] 1 c = ![a, c] := by
      ext i
      fin_cases i <;> simp [Function.update]
    simpa only [hu, hu₁, smul_eq_mul] using h
  have caO (a : E) : a = ∑ j, (g.inner x (b j) a) • b j := by
    symm
    exact b.sum_repr' a
  have uUT (a c : E) :
      R x a c = ∑ j, (g.inner x (b j) a) * R x (b j) c := by
    conv_lhs => rw [caO a]
    have hsum (f : Fin (Module.finrank ℝ E) → E) :
        R x (∑ j, f j) c = ∑ j, R x (f j) c := by
      classical
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        simpa only [zero_smul, zero_mul] using oKn 0 (0 : E) c
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj, uUR, ih]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [oKn]
  have uUU (a c : E) :
      R x a c = ∑ j, (g.inner x (b j) c) * R x a (b j) := by
    conv_lhs => rw [caO c]
    have hsum (f : Fin (Module.finrank ℝ E) → E) :
        R x a (∑ j, f j) = ∑ j, R x a (f j) := by
      classical
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        simpa only [zero_smul, zero_mul] using oKo 0 a (0 : E)
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj, uUS, ih]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [oKo]
  have hcons (a c d f : E) : Fin.cons a (Fin.cons c ![d, f]) = ![a, c, d, f] := by
    ext i
    fin_cases i <;> rfl
  have lhX (i : Fin (Module.finrank ℝ E)) :
      H x ![u, b i, b i, v] - H x ![b i, u, b i, v] =
        -(∑ j, A x (Function.update ![b i, v] j (K x u (b i) (![b i, v] j)))) := by
    have hc := d40 D
      (isSmoothCovariantTensor_ricciEvaluation D) x u (b i) ![b i, v]
    simpa only [hcons] using hc
  have jyY :
      ∑ i, (H x ![u, b i, b i, v] - H x ![b i, u, b i, v]) =
        -∑ i, (R x (K x u (b i) (b i)) v + R x (b i) (K x u (b i) v)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lhX i]
    rw [Fin.sum_univ_two]
    simp [A, R, aO.v9, Function.update]
  have cZj :
      ∑ i, R x (K x u (b i) (b i)) v =
        ∑ i, ∑ j, D.jW x u (b i) (b j) (b i) * R x (b j) v := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [uUT]
    apply Finset.sum_congr rfl
    intro j hj
    rw [g.symm]
    rfl
  have aZC :
      ∑ i, R x (b i) (K x u (b i) v) =
        -(∑ i, ∑ j, D.jW x u (b i) v (b j) * R x (b i) (b j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [uUU]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [g.symm]
    change D.jW x u (b i) (b j) v * R x (b i) (b j) =
      -(D.jW x u (b i) v (b j) * R x (b i) (b j))
    rw [ayW]
    ring
  have uUV :
      ∑ i, ∑ j, D.jW x u (b i) (b j) (b i) * R x (b j) v =
        ∑ i, R x u (b i) * R x (b i) v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul]
    congr 1
  have eOk :
      ∑ i, (H x ![u, b i, b i, v] - H x ![b i, u, b i, v]) =
        (∑ i, ∑ j, D.jW x u (b i) v (b j) * R x (b i) (b j)) -
          ∑ i, R x u (b i) * R x (b i) v := by
    calc
      _ = -∑ i, (R x (K x u (b i) (b i)) v + R x (b i) (K x u (b i) v)) := jyY
      _ = _ := by
        rw [Finset.sum_add_distrib, cZj, aZC, uUV]
        ring
  unfold aO.bhf
  simpa only [H, b, R, K, mul_sub] using congrArg (fun z : ℝ ↦ 2 * z) eOk
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def a2W (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M (k + 2)) : r6 n M k :=
  fun x v ↦ ∑ i, T x (Fin.append v ![g.orthonormalBasis x i, g.orthonormalBasis x i])
private theorem lh3 {α : Type*} {k l : ℕ}
    (v : Fin k → α) (w : Fin l → α) (i : Fin k) (a : α) :
    Function.update (Fin.append v w) (Fin.castAdd l i) a =
      Fin.append (Function.update v i a) w := by
  classical
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro b
    by_cases hb : b = i
    · subst b
      simp only [Function.update_self, Fin.append_left]
    · have hne : Fin.castAdd l b ≠ Fin.castAdd l i := by
        intro he
        apply hb
        exact Fin.castAdd_injective k l he
      simp only [Function.update_of_ne hne, Fin.append_left, Function.update_of_ne hb]
  · intro b
    have hne : Fin.natAdd k b ≠ Fin.castAdd l i := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp only [Function.update_of_ne hne, Fin.append_right]
private theorem ibE {α : Type*} {k l : ℕ}
    (v : Fin k → α) (w : Fin l → α) (i : Fin l) (a : α) :
    Function.update (Fin.append v w) (Fin.natAdd k i) a =
      Fin.append v (Function.update w i a) := by
  classical
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro b
    have hne : Fin.castAdd l b ≠ Fin.natAdd k i := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp only [Function.update_of_ne hne, Fin.append_left]
  · intro b
    by_cases hb : b = i
    · subst b
      simp only [Function.update_self, Fin.append_right]
    · have hne : Fin.natAdd k b ≠ Fin.natAdd k i := by
        intro he
        apply hb
        apply Fin.ext
        have hv := congrArg Fin.val he
        simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using hv
      simp only [Function.update_of_ne hne, Fin.append_right, Function.update_of_ne hb]
omit [Qg (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
private theorem lh4 {E F : Type*}
    [Ql E] [Qu ℝ E] [Ql F] [Qu ℝ F]
    {L : M → E →L[ℝ] F} {v : M → E} {x : M}
    (hL : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) L x)
    (hv : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) v x) (a : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ L y (v y)) x a =
      L x (mvfderiv (𝓡 n) v x a) + mvfderiv (𝓡 n) L x a (v x) := by
  have happ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (L x, v x))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (L x, v x)))
  have hm := happ.hasMFDerivAt.comp x (hL.hasMFDerivAt.prodMk hv.hasMFDerivAt)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply] using!
    congrArg (fun K ↦ K a) hm.mfderiv
omit [Qg (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
private theorem jy1 {E F : Type*}
    [Ql E] [Qu ℝ E] [Ql F] [Qu ℝ F]
    {L : M → E →L[ℝ] F} {x : M}
    (hL : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) L x)
    (a : Qc (𝓡 n) x) (v : E) :
    mvfderiv (𝓡 n) (fun y ↦ L y v) x a = mvfderiv (𝓡 n) L x a v := by
  simpa only [mvfderiv_const, zero_apply, map_zero, zero_add] using!
    lh4 hL (mdifferentiableAt_const (c := v)) a
set_option backward.isDefEq.respectTransparency false in
private theorem oJ3 {g : RiemannianMetric n M} (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U) {A : (x : M) → Qc (𝓡 n) x}
    {V : Fin k → (x : M) → Qc (𝓡 n) x}
    (hA : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hV : ∀ i, Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ V i y)) x (A x) =
      D.j7 T x (Fin.cons (A x) (fun i ↦ V i x)) +
        ∑ i, T x (Function.update (fun j ↦ V j x) i (D.connection (V i) x (A x))) := by
  let AV : Fin (k + 1) → (y : M) → Qc (𝓡 n) y := Fin.cons A V
  have hAV (i : Fin (k + 1)) : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (AV i)) U := by
    cases i using Fin.cases with
    | zero => exact hA
    | succ i => exact hV i
  have he := bWh D hT hU hAV hx
  have hpoint : (fun i ↦ AV i x) = Fin.cons (A x) (fun i ↦ V i x) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [hpoint] at he
  simp only [aHm, AV, Fin.cons_succ, Fin.cons_zero] at he
  exact sub_eq_iff_eq_add.mp he
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oJ4 (g : RiemannianMetric n M) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {V : Fin k → (x : M) → Qc (𝓡 n) x}
    (hV : ∀ i, Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) (x : M) (hx : x ∈ U) :
    let E := Qa ℝ (Fin n)
    let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
    ∃ L : M → E →L[ℝ] E,
      Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ L x ∧
      (∀ y ∈ U ∩ e.baseSet, ∀ a b : E,
        g.inner y (e.symmL ℝ y (L y a)) (e.symmL ℝ y b) =
          T y (Fin.append (fun i ↦ V i y) ![e.symmL ℝ y a, e.symmL ℝ y b])) ∧
      ∀ y ∈ U ∩ e.baseSet,
        LinearMap.trace ℝ E (L y).toLinearMap = a2W g T y (fun i ↦ V i y) := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  choose P hP using hT.1
  let R := fun y a b ↦ T y (Fin.append (fun i ↦ V i y) ![a, b])
  have hRT (y : M) (a b : Qc (𝓡 n) y) :
      R y a b = P y (Fin.append (fun i ↦ V i y) ![a, b]) := hP y _
  have hu0 {y : M} (a b z : Qc (𝓡 n) y) :
      Function.update ![a, b] 0 z = ![z, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu1 {y : M} (a b z : Qc (𝓡 n) y) :
      Function.update ![a, b] 1 z = ![a, z] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have ha1 (y : M) (a b c : Qc (𝓡 n) y) :
      R y (a + b) c = R y a c + R y b c := by
    simp only [hRT]
    simpa only [ibE, hu0] using
      (P y).map_update_add (Fin.append (fun i ↦ V i y) ![a, c]) (Fin.natAdd k 0) a b
  have ha2 (y : M) (a b c : Qc (𝓡 n) y) :
      R y c (a + b) = R y c a + R y c b := by
    simp only [hRT]
    simpa only [ibE, hu1] using
      (P y).map_update_add (Fin.append (fun i ↦ V i y) ![c, a]) (Fin.natAdd k 1) a b
  have hs1 (y : M) (c : ℝ) (a b : Qc (𝓡 n) y) :
      R y (c • a) b = c • R y a b := by
    simp only [hRT]
    simpa only [ibE, hu0] using
      (P y).map_update_smul (Fin.append (fun i ↦ V i y) ![a, b]) (Fin.natAdd k 0) c a
  have hs2 (y : M) (c : ℝ) (a b : Qc (𝓡 n) y) :
      R y a (c • b) = c • R y a b := by
    simp only [hRT]
    simpa only [ibE, hu1] using
      (P y).map_update_smul (Fin.append (fun i ↦ V i y) ![a, b]) (Fin.natAdd k 1) c b
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have xQ : x ∈ O := ⟨hx, hxe⟩
  let S := fun y ↦ e.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ e.baseSet) :
      FiberBundle.extend E (S x v) y = S y v := by
    change e.symm y (e ⟨x, e.symmL ℝ x v⟩).2 = e.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hxe,
      e.continuousLinearMapAt_symmL hxe, e.symmL_apply hy]
  have hS (v : E) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (fun y ↦ S y v)) e.baseSet := by
    apply (avC (S x v)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (g.inner y).bilinearComp (S y) (S y)
  let C : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ R y (S y v) (S y w)
            map_add' := by intro a b; rw [map_add, ha2]
            map_smul' := by intro c a; rw [map_smul, hs2]; rfl }
        map_add' := by
          intro a b
          ext w
          change R y (S y (a + b)) (S y w) = _
          rw [map_add, ha1]
          rfl
        map_smul' := by
          intro c a
          ext w
          change R y (S y (c • a)) (S y w) = _
          rw [map_smul, hs1]
          rfl }
  have hB : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x := by
    apply bkb
    intro v
    apply bkb
    intro w
    exact ((hS v).inner_bundle (hS w)).contMDiffAt (e.open_baseSet.mem_nhds hxe)
  have hC : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ C x := by
    apply bkb
    intro v
    apply bkb
    intro w
    let W : Fin (k + 2) → (y : M) → Qc (𝓡 n) y :=
      Fin.append V ![fun y ↦ S y v, fun y ↦ S y w]
    have hW (i : Fin (k + 2)) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
        ∞ (T% (W i)) O := by
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [W, Fin.append_left] using (hV j).mono Set.inter_subset_left
      · intro j
        fin_cases j
        · simpa [W, Fin.append_right] using!
            (hS v).mono Set.inter_subset_right
        · simpa [W, Fin.append_right] using!
            (hS w).mono Set.inter_subset_right
    have hpoint (y : M) : (fun i ↦ W i y) = Fin.append (fun i ↦ V i y) ![S y v, S y w] := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [W, Fin.append_left]
      · intro j
        simp only [W, Fin.append_right]
        fin_cases j <;> rfl
    simpa only [hpoint] using! (hT.2 O hO W hW).contMDiffAt (hO.mem_nhds xQ)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let G : M → E →L[ℝ] E := fun y ↦ Q.toContinuousLinearMap.comp (B y)
  let H : M → E →L[ℝ] E := fun y ↦ Q.toContinuousLinearMap.comp (C y)
  have hG : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ G x := contMDiffAt_const.clm_comp hB
  have hH : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ H x := contMDiffAt_const.clm_comp hC
  have hInv {y : M} (hy : y ∈ e.baseSet) : (G y).IsInvertible := by
    have hz (v : E) (hv : G y v = 0) : v = 0 := by
      have hBv : B y v = 0 := Q.injective (by simpa [G] using hv)
      have hi : g.inner y (S y v) (S y v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S y v = 0 := by
        by_contra hne
        exact (ne_of_gt (g.pos y _ hne)) hi
      have hv' := congrArg (e.continuousLinearMapAt ℝ y) hSv
      simpa only [S, e.continuousLinearMapAt_symmL hy, map_zero] using hv'
    have hinj : Function.Injective (G y) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (G y) := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective (G y).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  let L := fun y ↦ (G y).inverse.comp (H y)
  have hL : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ L x :=
    ((hInv hxe).contDiffAt_map_inverse.contMDiffAt.comp x hG).clm_comp hH
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let tr := fun y ↦ ∑ i, b.repr (L y (b i)) i
  have htr : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ tr x := by
    apply ContMDiffAt.sum
    intro i _
    exact (b.coord i).toContinuousLinearMap.contMDiffAt.comp x
      (hL.clm_apply contMDiffAt_const)
  have er8 (y : M) : LinearMap.trace ℝ E (L y).toLinearMap = tr y := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, tr]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have heq {y : M} (hy : y ∈ e.baseSet) : tr y = a2W g T y (fun i ↦ V i y) := by
    let e' := (e.continuousLinearEquivAt ℝ y hy).symm
    let K := e'.toLinearEquiv.conj (L y).toLinearMap
    have hrec (v : E) : B y (L y v) = C y v := by
      apply Q.injective
      change G y ((G y).inverse (H y v)) = H y v
      exact (hInv hy).self_apply_inverse _
    have hK (a b : Qc (𝓡 n) y) : g.inner y (K a) b = R y a b := by
      have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e'.symm b)) (hrec (e'.symm a))
      have hSe (v : E) : S y v = e' v :=
        (congrFun (e.symm_continuousLinearEquivAt_eq hy) v).symm
      change g.inner y (S y (L y (e'.symm a))) (S y (e'.symm b)) =
        R y (S y (e'.symm a)) (S y (e'.symm b)) at h
      simp only [hSe, e'.apply_symm_apply] at h
      exact h
    calc
      tr y = LinearMap.trace ℝ E (L y).toLinearMap := (er8 y).symm
      _ = LinearMap.trace ℝ (Qc (𝓡 n) y) K :=
        (LinearMap.trace_conj' (L y).toLinearMap e'.toLinearEquiv).symm
      _ = ∑ i, inner ℝ (g.orthonormalBasis y i) (K (g.orthonormalBasis y i)) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (g.orthonormalBasis y).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change g.inner y (g.orthonormalBasis y i) (K (g.orthonormalBasis y i)) =
          R y (g.orthonormalBasis y i) (g.orthonormalBasis y i)
        rw [g.symm, hK]
  refine ⟨L, hL, ?_, ?_⟩
  · intro y hy a b
    have hh : B y (L y a) = C y a := by
      apply Q.injective
      exact (hInv hy.2).self_apply_inverse (H y a)
    exact congrArg (fun f : E →L[ℝ] ℝ ↦ f b) hh
  · intro y hy
    rw [er8]
    exact heq hy.2
set_option backward.isDefEq.respectTransparency false in
theorem oJ5 (g : RiemannianMetric n M) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {V : Fin k → (x : M) → Qc (𝓡 n) x}
    (hV : ∀ i, Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ a2W g T x (fun i ↦ V i x)) U := by
  intro x hx
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  obtain ⟨L, hL, _, htr⟩ := oJ4 g hT hU hV x hx
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hs : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ LinearMap.trace ℝ E (L y).toLinearMap) x := by
    have heq (y : M) : LinearMap.trace ℝ E (L y).toLinearMap = ∑ i, b.repr (L y (b i)) i := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    simp_rw [heq]
    exact ContMDiffAt.sum (fun i _ ↦ (b.coord i).toContinuousLinearMap.contMDiffAt.comp x
      (hL.clm_apply contMDiffAt_const))
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [(hU.inter e.open_baseSet).mem_nhds
    (show x ∈ U ∩ e.baseSet from ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩)] with y hy
  exact (htr y hy).symm
theorem ffE (g : RiemannianMetric n M) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T) :
    vX (a2W g T) := by
  classical
  constructor
  · intro x
    obtain ⟨L, hL⟩ := hT.1 x
    refine ⟨MultilinearMap.mk' (R := ℝ) (a2W g T x) ?_ ?_, fun _ ↦ rfl⟩
    · intro v i a b
      simp only [a2W, ← lh3, hL, L.map_update_add,
        Finset.sum_add_distrib]
    · intro v i c a
      simp only [a2W, ← lh3, hL, L.map_update_smul,
        Finset.smul_sum]
  · intro U hU V hV
    exact oJ5 g hT hU hV
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uUw {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T)
    {U : Set M} (hU : IsOpen U) {A : (x : M) → Qc (𝓡 n) x}
    {V : Fin k → (x : M) → Qc (𝓡 n) x}
    (hA : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hV : ∀ i, Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y ↦ a2W g T y (fun i ↦ V i y)) x (A x) =
      a2W g (D.j7 T) x
        (Fin.cons (A x) (fun i ↦ V i x)) +
      ∑ j, a2W g T x
        (Function.update (fun i ↦ V i x) j (D.connection (V j) x (A x))) := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have xQ : x ∈ O := ⟨hx, hxe⟩
  let S := fun y ↦ e.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ e.baseSet) :
      FiberBundle.extend E (S x v) y = S y v := by
    change e.symm y (e ⟨x, e.symmL ℝ x v⟩).2 = e.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hxe,
      e.continuousLinearMapAt_symmL hxe, e.symmL_apply hy]
  have hS (v : E) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (fun y ↦ S y v)) e.baseSet := by
    apply (avC (S x v)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  have hSd (v : E) := ((hS v).contMDiffAt (e.open_baseSet.mem_nhds hxe)).mdifferentiableAt
    (by simp)
  obtain ⟨L, hL, ckz, lhV⟩ := oJ4 g hT hU hV x hx
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (g.inner y).bilinearComp (S y) (S y)
  have hB : Qs (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x := by
    apply bkb
    intro u
    apply bkb
    intro v
    exact ((hS u).inner_bundle (hS v)).contMDiffAt (e.open_baseSet.mem_nhds hxe)
  let C : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ e.continuousLinearMapAt ℝ x
        (D.connection (fun y ↦ S y u) x (A x))
      map_add' := by
        intro u v
        have he : (fun y ↦ S y (u + v)) = (fun y ↦ S y u) + (fun y ↦ S y v) := by
          funext y
          exact map_add (S y) u v
        rw [he, D.connection.isCovariantDerivativeOnUniv.add (hSd u) (hSd v),
          add_apply, map_add]
      map_smul' := by
        intro c u
        have he : (fun y ↦ S y (c • u)) = c • (fun y ↦ S y u) := by
          funext y
          exact map_smul (S y) c u
        rw [he, D.connection.isCovariantDerivativeOnUniv.smul_const c (hSd u),
          smul_apply, map_smul]
        rfl }
  have hC (u : E) : S x (C u) = D.connection (fun y ↦ S y u) x (A x) :=
    e.symmL_continuousLinearMapAt hxe _
  let dL := mvfderiv (𝓡 n) L x (A x)
  let N := dL - (L x).comp C + C.comp (L x)
  have hBd (u v : E) :
      mvfderiv (𝓡 n) B x (A x) u v = B x (C u) v + B x u (C v) := by
    have he : mvfderiv (𝓡 n) (fun y ↦ B y u v) x (A x) =
        mvfderiv (𝓡 n) B x (A x) u v := by
      rw [jy1 ((hB.clm_apply contMDiffAt_const).mdifferentiableAt (by simp)),
        jy1 (hB.mdifferentiableAt (by simp))]
    rw [← he]
    change mvfderiv (𝓡 n) (fun y ↦ g.inner y (S y u) (S y v)) x (A x) =
      g.inner x (S x (C u)) (S x v) + g.inner x (S x u) (S x (C v))
    rw [hC, hC]
    exact bFF D A (hSd u) (hSd v)
  have hu0 (a b z : Qc (𝓡 n) x) :
      Function.update ![a, b] 0 z = ![z, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu1 (a b z : Qc (𝓡 n) x) :
      Function.update ![a, b] 1 z = ![a, z] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hN (u v : E) : B x (N u) v =
      D.j7 T x
        (Fin.cons (A x) (Fin.append (fun i ↦ V i x) ![S x u, S x v])) +
      ∑ j, T x (Fin.append
        (Function.update (fun i ↦ V i x) j (D.connection (V j) x (A x))) ![S x u, S x v]) := by
    let W : Fin (k + 2) → (y : M) → Qc (𝓡 n) y :=
      Fin.append V ![fun y ↦ S y u, fun y ↦ S y v]
    have hW (i : Fin (k + 2)) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
        ∞ (T% (W i)) O := by
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [W, Fin.append_left] using (hV j).mono Set.inter_subset_left
      · intro j
        fin_cases j
        · simpa [W, Fin.append_right] using! (hS u).mono Set.inter_subset_right
        · simpa [W, Fin.append_right] using! (hS v).mono Set.inter_subset_right
    have hpoint (y : M) : (fun i ↦ W i y) =
        Fin.append (fun i ↦ V i y) ![S y u, S y v] := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [W, Fin.append_left]
      · intro j
        simp only [W, Fin.append_right]
        fin_cases j <;> rfl
    have hp := oJ3 D hT hO (hA.mono Set.inter_subset_left) hW xQ
    simp only [hpoint, Fin.sum_univ_add, lh3, ibE,
      W, Fin.append_left, Fin.append_right, Fin.sum_univ_two, hu0, hu1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
    have hloc : (fun y ↦ B y (L y u) v) =ᶠ[𝓝 x]
        (fun y ↦ T y (Fin.append (fun i ↦ V i y) ![S y u, S y v])) := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      exact ckz y hy u v
    have hd : mvfderiv (𝓡 n) (fun y ↦ B y (L y u) v) x (A x) =
        mvfderiv (𝓡 n)
          (fun y ↦ T y (Fin.append (fun i ↦ V i y) ![S y u, S y v])) x (A x) := by
      have he : mvfderiv (𝓡 n) (fun y ↦ B y (L y u) v) x =
          mvfderiv (𝓡 n)
            (fun y ↦ T y (Fin.append (fun i ↦ V i y) ![S y u, S y v])) x :=
        hloc.mfderiv_eq
      exact congrArg (fun K ↦ K (A x)) he
    rw [jy1
      ((hB.clm_apply (hL.clm_apply contMDiffAt_const)).mdifferentiableAt (by simp)),
      lh4 (hB.mdifferentiableAt (by simp))
        ((hL.clm_apply contMDiffAt_const).mdifferentiableAt (by simp)),
      add_apply, jy1 (hL.mdifferentiableAt (by simp)), hBd, hp] at hd
    have h1 := ckz x xQ (C u) v
    have h2 := ckz x xQ u (C v)
    change B x (L x (C u)) v = _ at h1
    change B x (L x u) (C v) = _ at h2
    rw [hC] at h1 h2
    simp only [N, ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_add, map_sub]
    change B x (dL u) v - B x (L x (C u)) v + B x (C (L x u)) v = _
    change B x (dL u) v + (B x (C (L x u)) v + B x (L x u) (C v)) = _ at hd
    linarith only [hd, h1, h2]
  have uUx : LinearMap.trace ℝ E N.toLinearMap = LinearMap.trace ℝ E dL.toLinearMap := by
    change LinearMap.trace ℝ E
      (dL.toLinearMap - (L x).toLinearMap.comp C.toLinearMap +
        C.toLinearMap.comp (L x).toLinearMap) = _
    rw [map_add, map_sub, LinearMap.trace_comp_comm' C.toLinearMap (L x).toLinearMap]
    ring
  let e' := (e.continuousLinearEquivAt ℝ x hxe).symm
  let K := e'.toLinearEquiv.conj N.toLinearMap
  have hSe (v : E) : S x v = e' v :=
    (congrFun (e.symm_continuousLinearEquivAt_eq hxe) v).symm
  have hK (a b : Qc (𝓡 n) x) : g.inner x (K a) b =
      D.j7 T x
        (Fin.cons (A x) (Fin.append (fun i ↦ V i x) ![a, b])) +
      ∑ j, T x (Fin.append
        (Function.update (fun i ↦ V i x) j (D.connection (V j) x (A x))) ![a, b]) := by
    have hh := hN (e'.symm a) (e'.symm b)
    change g.inner x (S x (N (e'.symm a))) (S x (e'.symm b)) = _ at hh
    simp only [hSe, e'.apply_symm_apply] at hh
    exact hh
  have uUy : LinearMap.trace ℝ E dL.toLinearMap =
      a2W g (D.j7 T) x
        (Fin.cons (A x) (fun i ↦ V i x)) +
      ∑ j, a2W g T x
        (Function.update (fun i ↦ V i x) j (D.connection (V j) x (A x))) := by
    rw [← uUx, ← LinearMap.trace_conj' N.toLinearMap e'.toLinearEquiv]
    change LinearMap.trace ℝ (Qc (𝓡 n) x) K = _
    have htrace : LinearMap.trace ℝ (Qc (𝓡 n) x) K =
        ∑ i, inner ℝ (g.orthonormalBasis x i) (K (g.orthonormalBasis x i)) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (g.orthonormalBasis x).toBasis]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [htrace]
    have hi (i) : inner ℝ (g.orthonormalBasis x i) (K (g.orthonormalBasis x i)) =
        g.inner x (K (g.orthonormalBasis x i)) (g.orthonormalBasis x i) :=
      g.symm x _ _
    simp only [hi, hK, Finset.sum_add_distrib, a2W]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 1
      simpa only [Fin.cast_refl, Function.comp_id] using
        (Fin.append_cons (A x) (fun j ↦ V j x)
          ![g.orthonormalBasis x i, g.orthonormalBasis x i]).symm
    · exact Finset.sum_comm
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  have uUz : mvfderiv (𝓡 n) (fun y ↦ tr (L y)) x (A x) = tr dL := by
    simpa only [mvfderiv_const, zero_apply, add_zero] using!
      lh4 (mdifferentiableAt_const (c := tr))
        (hL.mdifferentiableAt (by simp)) (A x)
  have hloc : (fun y ↦ a2W g T y (fun i ↦ V i y)) =ᶠ[𝓝 x]
      (fun y ↦ tr (L y)) := by
    filter_upwards [hO.mem_nhds xQ] with y hy
    exact (lhV y hy).symm
  have hd : mvfderiv (𝓡 n) (fun y ↦ a2W g T y (fun i ↦ V i y)) x =
      mvfderiv (𝓡 n) (fun y ↦ tr (L y)) x := hloc.mfderiv_eq
  rw [hd, uUz]
  exact uUy
set_option backward.isDefEq.respectTransparency false in
theorem d7p {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T)
    (x : M) (v : Fin (k + 1) → Qc (𝓡 n) x) :
    D.j7 (a2W g T) x v =
      a2W g (D.j7 T) x v := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  let A := FiberBundle.extend E (v 0)
  let V (i : Fin k) := FiberBundle.extend E (v i.succ)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hA : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% A) e.baseSet :=
    avC (v 0)
  have hV (i : Fin k) : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E))
      ∞ (T% (V i)) e.baseSet := avC (v i.succ)
  have h1 := uUw D hT e.open_baseSet hA hV hx
  have h2 := oJ3 D (ffE g hT)
    e.open_baseSet hA hV hx
  have he : Fin.cons (A x) (fun i ↦ V i x) = v := by
    funext i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, A, V,
      FiberBundle.extend_apply_self]
  rw [he] at h1 h2
  exact add_right_cancel (h2.symm.trans h1)
end PoincareMT.aaH
end
section
open Set Filter Function
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem uXr
    {cold aCO : Qn M E}
    (ho : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cold cold.source)
    (hoi : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qk (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    (hni : Qk 𝓘(ℝ, E) (𝓡 n) ∞ aCO.symm aCO.target)
    {x : E} (hx : x ∈ cold.target) (hy : cold.symm x ∈ aCO.source)
    {bFI bi7 : E →L[ℝ] E}
    (hmatch : ∀ v, ayx aCO (bi7 v) (cold.symm x) =
      ayx cold (bFI v) (cold.symm x)) :
    bi7 = (fderiv ℝ (aCO ∘ cold.symm) x).comp bFI := by
  apply ContinuousLinearMap.ext
  intro v
  have htr := oK6 ho hoi hn hni hx hy (bFI v)
  have he := congrArg (mvfderiv (𝓡 n) aCO (cold.symm x))
    ((hmatch v).trans htr.symm)
  simpa only [cZC hn hni hy, ContinuousLinearMap.comp_apply] using he
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uXs
    (x : E) (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (hB : ∀ u v, B u v = B v u) :
    let Q : E → E := fun z => x + A z + (1 / 2 : ℝ) • B z z
    Qj ℝ ∞ Q ∧ Q 0 = x ∧ fderiv ℝ Q 0 = A ∧
      fderiv ℝ (fderiv ℝ Q) 0 = B := by
  let Q : E → E := fun z => x + A z + (1 / 2 : ℝ) • B z z
  have hQ : Qj ℝ ∞ Q := by
    simpa +instances only [Q, Pi.add_apply, Pi.smul_apply] using!
      ((contDiff_const.add A.contDiff).add
        ((B.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ)))
  have hd (z : E) : Jd Q (A + B z) z := by
    have h := (B.hasFDerivAt_of_bilinear
      (hasFDerivAt_id z) (hasFDerivAt_id z)).const_smul (1 / 2 : ℝ)
    have he : (1 / 2 : ℝ) •
        (B.precompR E z (ContinuousLinearMap.id ℝ E) +
          B.precompL E (ContinuousLinearMap.id ℝ E) z) = B z := by
      ext v : 1
      change (1 / 2 : ℝ) • (B z v + B v z) = B z v
      rw [hB v z]
      module
    simp only [id_eq] at h
    rw [he] at h
    simpa +instances only [Q, Pi.add_apply, Pi.smul_apply, zero_add] using!
      ((hasFDerivAt_const x z).add A.hasFDerivAt).add h
  have hdf : fderiv ℝ Q = fun z => A + B z := funext fun z => (hd z).fderiv
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simp [Q]
  · simpa only [map_zero, add_zero] using (hd 0).fderiv
  · rw [hdf]
    exact ((B.hasFDerivAt (x := (0 : E))).const_add A).fderiv
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oK7
    (x : E) (A : E →L[ℝ] E) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ u v, Γ u v = Γ v u) :
    let Q : E → E := fun z => x + A z - (1 / 2 : ℝ) • Γ (A z) (A z)
    Qj ℝ ∞ Q ∧ Q 0 = x ∧ fderiv ℝ Q 0 = A ∧
      fderiv ℝ (fderiv ℝ Q) 0 = -Γ.bilinearComp A A := by
  let B : E →L[ℝ] E →L[ℝ] E := -Γ.bilinearComp A A
  have hB (u v : E) : B u v = B v u := by
    change -Γ (A u) (A v) = -Γ (A v) (A u)
    rw [hΓ]
  simpa +instances only [B, neg_apply, ContinuousLinearMap.bilinearComp_apply,
    smul_neg, sub_eq_add_neg] using! uXs x A B hB
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uXt
    {F H : E → E} {U : Set E} (hU : IsOpen U)
    (hH : Qq ℝ ∞ H U) (hF : Qj ℝ ∞ F)
    {x : E} (hx : F x ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ (H ∘ F)) x u v =
      fderiv ℝ (fderiv ℝ H) (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) +
        fderiv ℝ H (F x) (fderiv ℝ (fderiv ℝ F) x u v) := by
  have cHA : Qo ℝ ∞ H (F x) := hH.contDiffAt (hU.mem_nhds hx)
  have hDH : Jd (fun z => fderiv ℝ H (F z))
      ((fderiv ℝ (fderiv ℝ H) (F x)).comp (fderiv ℝ F x)) x :=
    ((cHA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt
  have hDF : Jd (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hComp := hDH.clm_comp hDF
  have he : fderiv ℝ (H ∘ F) =ᶠ[𝓝 x]
      (fun z => (fderiv ℝ H (F z)).comp (fderiv ℝ F z)) := by
    filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with z hz
    exact fderiv_comp z ((hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (hF.differentiable (by simp) z)
  have hd := (hComp.congr_of_eventuallyEq he).fderiv
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, add_comm] using!
    congrArg (fun B : E →L[ℝ] E →L[ℝ] E => B u v) hd
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXu [T2Space M] (D : aO g)
    {cold aCO : Qn M E}
    (ho : Qk (𝓡 n) 𝓘(ℝ, E) ∞ cold cold.source)
    (hoi : Qk 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qk (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    (hni : Qk 𝓘(ℝ, E) (𝓡 n) ∞ aCO.symm aCO.target)
    {x : E} (hx : x ∈ cold.target) (hy : cold.symm x ∈ aCO.source)
    (s : ℝ) (bFI bi7 : E →L[ℝ] E)
    (hP : bi7 = (fderiv ℝ (aCO ∘ cold.symm) x).comp bFI) :
    let tau : E → E := aCO ∘ cold.symm
    let y : E := tau x
    let L : E →L[ℝ] E := s • bi7
    let B : E →L[ℝ] E →L[ℝ] E :=
      -(axl D aCO y).bilinearComp L L
    let old : E → E := fun z => x + s • bFI z - (1 / 2 : ℝ) •
      axl D cold x (s • bFI z) (s • bFI z)
    let endpoint : E → E := tau ∘ old
    let raw : E → E := fun z => y + s • bi7 z - (1 / 2 : ℝ) •
      axl D aCO y (s • bi7 z) (s • bi7 z)
    Qo ℝ ∞ endpoint 0 ∧ endpoint 0 = y ∧
      fderiv ℝ endpoint 0 = L ∧ fderiv ℝ (fderiv ℝ endpoint) 0 = B ∧
      endpoint 0 = raw 0 ∧ fderiv ℝ endpoint 0 = fderiv ℝ raw 0 ∧
      fderiv ℝ (fderiv ℝ endpoint) 0 = fderiv ℝ (fderiv ℝ raw) 0 := by
  let tau : E → E := aCO ∘ cold.symm
  let y : E := tau x
  let L : E →L[ℝ] E := s • bi7
  let B : E →L[ℝ] E →L[ℝ] E :=
    -(axl D aCO y).bilinearComp L L
  let old : E → E := fun z => x + s • bFI z - (1 / 2 : ℝ) •
    axl D cold x (s • bFI z) (s • bFI z)
  let endpoint : E → E := tau ∘ old
  let raw : E → E := fun z => y + s • bi7 z - (1 / 2 : ℝ) •
    axl D aCO y (s • bi7 z) (s • bi7 z)
  change Qo ℝ ∞ endpoint 0 ∧ endpoint 0 = y ∧
    fderiv ℝ endpoint 0 = L ∧ fderiv ℝ (fderiv ℝ endpoint) 0 = B ∧
    endpoint 0 = raw 0 ∧ fderiv ℝ endpoint 0 = fderiv ℝ raw 0 ∧
    fderiv ℝ (fderiv ℝ endpoint) 0 = fderiv ℝ (fderiv ℝ raw) 0
  have esj : Qj ℝ ∞ old ∧ old 0 = x ∧ fderiv ℝ old 0 = s • bFI ∧
      fderiv ℝ (fderiv ℝ old) 0 =
        -(axl D cold x).bilinearComp (s • bFI) (s • bFI) := by
    simpa only [old, smul_apply] using
      oK7 x (s • bFI) (axl D cold x)
        (gwH D ho hoi hx)
  have li0 : Qj ℝ ∞ raw ∧ raw 0 = y ∧ fderiv ℝ raw 0 = L ∧
      fderiv ℝ (fderiv ℝ raw) 0 = B := by
    simpa only [raw, B, L, smul_apply] using
      oK7 y L (axl D aCO y)
        (gwH D hn hni (aCO.map_source hy))
  let W : Set E := cold.target ∩ cold.symm ⁻¹' aCO.source
  have hW : IsOpen W := cold.isOpen_inter_preimage_symm aCO.open_source
  have aC3 : Qq ℝ ∞ tau W := li1 hoi hn
  have jzg : old 0 ∈ W := by rw [esj.2.1]; exact ⟨hx, hy⟩
  have oK8 := aC3.contDiffAt (hW.mem_nhds jzg)
  have dAX : Qo ℝ ∞ endpoint 0 := oK8.comp 0 esj.1.contDiffAt
  have hAP : (fderiv ℝ tau x).comp (s • bFI) = L := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [L, hP, tau, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  have oK9 (v : E) : fderiv ℝ tau x ((s • bFI) v) = L v :=
    congrArg (fun A : E →L[ℝ] E => A v) hAP
  have dQI : endpoint 0 = y := by
    change tau (old 0) = tau x
    rw [esj.2.1]
  have cZj : fderiv ℝ endpoint 0 = L := by
    change fderiv ℝ (tau ∘ old) 0 = L
    rw [fderiv_comp 0 (oK8.differentiableAt (by simp))
      (esj.1.differentiable (by simp) 0), esj.2.1, esj.2.2.1]
    exact hAP
  have aZC : fderiv ℝ (fderiv ℝ endpoint) 0 = B := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hchain := uXt hW aC3 esj.1 jzg u v
    rw [esj.2.1, esj.2.2.1, esj.2.2.2] at hchain
    simp only [neg_apply, ContinuousLinearMap.bilinearComp_apply, map_neg] at hchain
    have htr := uXv D ho hoi hn hni hx hy
      ((s • bFI) u) ((s • bFI) v)
    change fderiv ℝ (fderiv ℝ tau) x ((s • bFI) u) ((s • bFI) v) +
      axl D aCO y (fderiv ℝ tau x ((s • bFI) u))
        (fderiv ℝ tau x ((s • bFI) v)) =
      fderiv ℝ tau x (axl D cold x ((s • bFI) u) ((s • bFI) v)) at htr
    rw [oK9 u, oK9 v] at htr
    calc
      fderiv ℝ (fderiv ℝ endpoint) 0 u v =
          fderiv ℝ (fderiv ℝ tau) x ((s • bFI) u) ((s • bFI) v) +
            -fderiv ℝ tau x
              (axl D cold x ((s • bFI) u) ((s • bFI) v)) := hchain
      _ = -axl D aCO y (L u) (L v) := by
        rw [eq_sub_of_add_eq htr]
        abel
      _ = B u v := rfl
  exact ⟨dAX, dQI, cZj, aZC, dQI.trans li0.2.1.symm,
    cZj.trans li0.2.2.1.symm, aZC.trans li0.2.2.2.symm⟩
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle NNReal
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXj [T2Space M]
    (D : aO g) {N : ℕ} (hN : 0 < N)
    (s : ℕ → ℝ) (hs : ∀ j < N, s j < s (j + 1))
    (c : Fin N → Qn M E)
    (hc : ∀ j, Qk (𝓡 n) 𝓘(ℝ, E) ∞ (c j) (c j).source)
    (hi : ∀ j, Qk 𝓘(ℝ, E) (𝓡 n) ∞ (c j).symm (c j).target)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : ∀ j : Fin N,
      MapsTo γ (Icc (s j.val) (s (j.val + 1))) (c j).source)
    (K : Fin N → ℝ≥0)
    (hK : ∀ j : Fin N, ∀ t ∈ Icc (s j.val) (s (j.val + 1)),
      ‖axl D (c j) (c j (γ t))
        (deriv ((c j) ∘ γ) t)‖ ≤ (K j : ℝ))
    (tO : ∀ j : Fin N,
      s (j.val + 1) - s j.val ≤ 1 / (2 * (K j : ℝ) + 1))
    (cf5 : E →L[ℝ] Qc (𝓡 n) (γ (s N))) :
    ∃ P : Fin N → ℝ → E →L[ℝ] E,
      (∀ j, Qq ℝ 1 (P j) (Icc (s j.val) (s (j.val + 1)))) ∧
      (∀ j t, t ∈ Icc (s j.val) (s (j.val + 1)) →
        Qh (P j)
          (-((axl D (c j) (c j (γ t))
            (deriv ((c j) ∘ γ) t)).comp (P j t)))
          (Icc (s j.val) (s (j.val + 1))) t) ∧
      (∀ (j : ℕ) (hj : j + 1 < N) (v : E),
        ayx (c ⟨j, (Nat.lt_succ_self j).trans hj⟩)
            (P ⟨j, (Nat.lt_succ_self j).trans hj⟩ (s (j + 1)) v)
            (γ (s (j + 1))) =
          ayx (c ⟨j + 1, hj⟩)
            (P ⟨j + 1, hj⟩ (s (j + 1)) v) (γ (s (j + 1)))) ∧
      (∀ (j : Fin N), j.val + 1 = N → ∀ v,
        ayx (c j) (P j (s N) v) (γ (s N)) = cf5 v) ∧
      ∀ (j : Fin N) t, t ∈ Icc (s j.val) (s (j.val + 1)) → ∀ v w,
        g.inner (γ t) (ayx (c j) (P j t v) (γ t))
          (ayx (c j) (P j t w) (γ t)) =
        g.inner (γ (s N)) (cf5 v) (cf5 w) := by
  classical
  let Suffix (k : ℕ) : Prop :=
    ∃ P : Fin N → ℝ → E →L[ℝ] E,
      (∀ j, k ≤ j.val →
        Qq ℝ 1 (P j) (Icc (s j.val) (s (j.val + 1)))) ∧
      (∀ j, k ≤ j.val → ∀ t, t ∈ Icc (s j.val) (s (j.val + 1)) →
        Qh (P j)
          (-((axl D (c j) (c j (γ t))
            (deriv ((c j) ∘ γ) t)).comp (P j t)))
          (Icc (s j.val) (s (j.val + 1))) t) ∧
      (∀ (j : ℕ) (hj : j + 1 < N), k ≤ j → ∀ v,
        ayx (c ⟨j, (Nat.lt_succ_self j).trans hj⟩)
            (P ⟨j, (Nat.lt_succ_self j).trans hj⟩ (s (j + 1)) v)
            (γ (s (j + 1))) =
          ayx (c ⟨j + 1, hj⟩)
            (P ⟨j + 1, hj⟩ (s (j + 1)) v) (γ (s (j + 1)))) ∧
      (∀ j, k ≤ j.val → j.val + 1 = N → ∀ v,
        ayx (c j) (P j (s N) v) (γ (s N)) = cf5 v) ∧
      ∀ j, k ≤ j.val → ∀ t, t ∈ Icc (s j.val) (s (j.val + 1)) → ∀ v w,
        g.inner (γ t) (ayx (c j) (P j t v) (γ t))
          (ayx (c j) (P j t w) (γ t)) =
        g.inner (γ (s N)) (cf5 v) (cf5 w)
  have hbase : Suffix N := by
    refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact False.elim ((not_le_of_gt j.isLt) hj)
    · intro j hj
      exact False.elim ((not_le_of_gt j.isLt) hj)
    · intro j hj hNj
      omega
    · intro j hj
      exact False.elim ((not_le_of_gt j.isLt) hj)
    · intro j hj
      exact False.elim ((not_le_of_gt j.isLt) hj)
  have hstep : ∀ k < N, 0 ≤ k → Suffix (k + 1) → Suffix k := by
    intro k hk _ htail
    obtain ⟨P, hP, hPd, liY, gwF, fMK⟩ := htail
    let i : Fin N := ⟨k, hk⟩
    let J : E →L[ℝ] Qc (𝓡 n) (γ (s (k + 1))) :=
      if hnext : k + 1 < N then
        (mvfderiv (𝓡 n) (c ⟨k + 1, hnext⟩) (γ (s (k + 1)))).inverse.comp
          (P ⟨k + 1, hnext⟩ (s (k + 1)))
      else cf5
    have h3o (hnext : k + 1 < N) (v : E) :
        J v = ayx (c ⟨k + 1, hnext⟩)
          (P ⟨k + 1, hnext⟩ (s (k + 1)) v) (γ (s (k + 1))) := by
      simp only [J, dif_pos hnext]
      rfl
    have ib0 (hlast : k + 1 = N) (v : E) : J v = cf5 v := by
      simp only [J, dif_neg (show ¬k + 1 < N by omega)]
      rfl
    have ib1 (v w : E) :
        g.inner (γ (s (k + 1))) (J v) (J w) =
          g.inner (γ (s N)) (cf5 v) (cf5 w) := by
      by_cases hnext : k + 1 < N
      · rw [h3o hnext, h3o hnext]
        exact fMK ⟨k + 1, hnext⟩ le_rfl (s (k + 1))
          ⟨le_rfl, (hs (k + 1) hnext).le⟩ v w
      · have hlast : k + 1 = N := by omega
        rw [ib0 hlast, ib0 hlast]
        exact congrArg (fun z => g.inner (γ (s z)) (cf5 v) (cf5 w)) hlast
    obtain ⟨F, hF, hFd, esi, daT⟩ :=
      uXl D (hc i) (hi i) (hs k hk) hγ
        (lU i) (K i) (hK i) (tO i) J
    let bi7 : Fin N → ℝ → E →L[ℝ] E :=
      fun j => if j.val = k then F else P j
    refine ⟨bi7, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j.val = k
      · have he : j = i := Fin.ext hjk
        subst j
        simpa only [bi7, i, ite_true] using hF
      · have hj' : k + 1 ≤ j.val := by omega
        simpa only [bi7, if_neg hjk] using hP j hj'
    · intro j hj t ht
      by_cases hjk : j.val = k
      · have he : j = i := Fin.ext hjk
        subst j
        simpa only [bi7, i, ite_true] using hFd t ht
      · have hj' : k + 1 ≤ j.val := by omega
        simpa only [bi7, if_neg hjk] using hPd j hj' t ht
    · intro j hj hkj v
      have oK4 : j + 1 ≠ k := by omega
      by_cases hjk : j = k
      · subst j
        simpa only [bi7, ite_true, if_neg oK4, i] using
          (esi v).trans (h3o hj v)
      · have hj' : k + 1 ≤ j := by omega
        simpa only [bi7, if_neg hjk, if_neg oK4] using liY j hj hj' v
    · intro j hj bIF v
      by_cases hjk : j.val = k
      · have he : j = i := Fin.ext hjk
        subst j
        have hlast : k + 1 = N := bIF
        have j6 := (esi v).trans (ib0 hlast v)
        have htime := congrArg (fun r : ℝ =>
          (ayx (c i) (F r v) (γ r) : E)) (congrArg s hlast.symm)
        simpa only [bi7, i, ite_true] using! htime.trans j6
      · have hj' : k + 1 ≤ j.val := by omega
        simpa only [bi7, if_neg hjk] using gwF j hj' bIF v
    · intro j hj t ht v w
      by_cases hjk : j.val = k
      · have he : j = i := Fin.ext hjk
        subst j
        simpa only [bi7, i, ite_true] using!
          (daT t ht v w).trans (ib1 v w)
      · have hj' : k + 1 ≤ j.val := by omega
        simpa only [bi7, if_neg hjk] using fMK j hj' t ht v w
  have hzero : Suffix 0 := Nat.decreasingInduction' hstep (Nat.zero_le N) hbase
  obtain ⟨P, hP, hPd, liY, gwF, fMK⟩ := hzero
  exact ⟨P, fun j => hP j (Nat.zero_le _),
    fun j => hPd j (Nat.zero_le _), fun j hj => liY j hj (Nat.zero_le _),
    fun j => gwF j (Nat.zero_le _), fun j => fMK j (Nat.zero_le _)⟩
end PoincareMT.aaH
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "V" => EuclideanSpace ℝ (Fin n)
private theorem ljn {f h : V → V}
    (hf : Qo ℝ 2 f 0) (hh : Qo ℝ 2 h 0) (v : V) :
    (fderiv ℝ (fderiv ℝ (f + h)) 0 v) v =
      (fderiv ℝ (fderiv ℝ f) 0 v) v + (fderiv ℝ (fderiv ℝ h) 0 v) v := by
  have he := congrArg
    (fun Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V => Q (fun _ => v))
    (iteratedFDeriv_add_apply (i := 2) hf hh)
  simpa only [add_apply, iteratedFDeriv_two_apply] using he
private theorem ljo {f h : V → V}
    (hf : Qo ℝ 2 f 0) (hh : Qo ℝ 2 h 0) (v : V) :
    (fderiv ℝ (fderiv ℝ (f - h)) 0 v) v =
      (fderiv ℝ (fderiv ℝ f) 0 v) v - (fderiv ℝ (fderiv ℝ h) 0 v) v := by
  have he := congrArg
    (fun Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V => Q (fun _ => v))
    (iteratedFDeriv_sub_apply (i := 2) hf hh)
  simpa only [sub_apply, iteratedFDeriv_two_apply] using he
private theorem ljp {f : V → V}
    (hf : Qo ℝ 2 f 0) (r : ℝ) (v : V) :
    (fderiv ℝ (fderiv ℝ (r • f)) 0 v) v =
      r • (fderiv ℝ (fderiv ℝ f) 0 v) v := by
  have he := congrArg
    (fun Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V => Q (fun _ => v))
    (iteratedFDeriv_const_smul_apply (i := 2) (a := r) hf)
  simpa only [smul_apply, iteratedFDeriv_two_apply] using he
set_option backward.isDefEq.respectTransparency false in
private theorem oLC
    (x : V) (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) :
    Qo ℝ 2 (bdM x A B) 0 ∧
      bdM x A B 0 = x ∧
      fderiv ℝ (bdM x A B) 0 = A ∧
      ∀ v, (fderiv ℝ (fderiv ℝ (bdM x A B)) 0 v) v = B v v := by
  let C : V →L[ℝ] V →L[ℝ] V := (1 / 2 : ℝ) • (B + B.flip)
  have hd (z : V) : Jd (bdM x A B) (A + C z) z := by
    have h := (B.hasFDerivAt_of_bilinear
      (hasFDerivAt_id z) (hasFDerivAt_id z)).const_smul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) •
        (B.precompR V z (ContinuousLinearMap.id ℝ V) +
          B.precompL V (ContinuousLinearMap.id ℝ V) z) = C z := by
      ext v : 1
      change (1 / 2 : ℝ) • (B z v + B v z) =
        (1 / 2 : ℝ) • (B z v + B v z)
      rfl
    simp only [id_eq] at h
    rw [heq] at h
    simpa +instances only [bdM, Pi.add_apply, Pi.smul_apply, zero_add]
      using! ((hasFDerivAt_const x z).add A.hasFDerivAt).add h
  have fO : fderiv ℝ (bdM x A B) = fun z => A + C z :=
    funext fun z => (hd z).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : Qo ℝ 2 (fun _ : V => x) 0 := contDiffAt_const
    simpa +instances only [bdM, Pi.add_apply, Pi.smul_apply] using!
      (hx.add A.contDiff.contDiffAt).add
        ((B.contDiff.contDiffAt.clm_apply contDiffAt_id).const_smul (1 / 2 : ℝ))
  · simp [bdM]
  · simpa only [map_zero, add_zero] using (hd 0).fderiv
  · intro v
    rw [fO, (C.hasFDerivAt.const_add A).fderiv]
    change (1 / 2 : ℝ) • (B v v + B v v) = B v v
    module
private theorem uYD {Y : Type*}
    [Ql Y] [Qu ℝ Y]
    {G : V → Y} {x : ℝ → V} {s : Set ℝ} {t : ℝ} {T : V}
    (hG : Je ℝ G (x t)) (hx : Qh x T s t) :
    Qh (fun a => G (x a)) (fderiv ℝ G (x t) T) s t := by
  exact HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := V) (E := Y)
    (l := G) (f := x) t hG.hasFDerivAt hx
private theorem uYE {X Y : Type*}
    [Ql X] [Qu ℝ X]
    [Ql Y] [Qu ℝ Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} {f' : X} {s : Set ℝ} {t : ℝ}
    (hf : Qh f f' s t) :
    Qh (fun a => L (f a)) (L f') s t := by
  exact HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := X) (E := Y)
    (l := L) (f := f) t L.hasFDerivAt hf
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uYF
    {G : ℝ → V →L[ℝ] V →L[ℝ] V} {A : ℝ → V →L[ℝ] V}
    {H : V →L[ℝ] V →L[ℝ] V} {J : V →L[ℝ] V} {s : Set ℝ} {t : ℝ}
    (hG : Qh G H s t) (hA : Qh A J s t) :
    Qh (fun a => -(G a).bilinearComp (A a) (A a))
      (-H.bilinearComp (A t) (A t) - (G t).bilinearComp J (A t) -
        (G t).bilinearComp (A t) J) s t := by
  let L :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V V).toLinearIsometry.toContinuousLinearMap
  have aCw {f : ℝ → V →L[ℝ] V →L[ℝ] V} {f' : V →L[ℝ] V →L[ℝ] V}
      (hf : Qh f f' s t) :
      Qh (fun a => (f a).flip) f'.flip s t := by
    have hh := uYE
      (X := V →L[ℝ] V →L[ℝ] V) (Y := V →L[ℝ] V →L[ℝ] V) L hf
    simpa +instances only [L, ContinuousLinearMap.coe_flipₗᵢ] using! hh
  have h := aCw ((aCw (hG.clm_comp hA)).clm_comp hA)
  have hneg : Qh
      (fun a => -(((G a).comp (A a)).flip.comp (A a)).flip)
      (-(((H.comp (A t) + (G t).comp J).flip.comp (A t) +
          ((G t).comp (A t)).flip.comp J).flip)) s t := by
    simpa +instances only [Pi.neg_apply] using!
      HasDerivWithinAt.neg (𝕜 := ℝ) (F := V →L[ℝ] V →L[ℝ] V) h
  have hfun :
      (fun a => -(((G a).comp (A a)).flip.comp (A a)).flip) =
        (fun a => -(G a).bilinearComp (A a) (A a)) := by
    funext a
    rfl
  rw [← hfun]
  have heq : -(((H.comp (A t) + (G t).comp J).flip.comp (A t) +
      ((G t).comp (A t)).flip.comp J).flip) =
      -H.bilinearComp (A t) (A t) - (G t).bilinearComp J (A t) -
        (G t).bilinearComp (A t) J := by
    ext v w : 2
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.bilinearComp_apply, add_apply, sub_apply, neg_apply]
    abel
  rw [heq] at hneg
  exact hneg
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uV2 [T2Space M] (D : aO g)
    {c : Qn M V}
    (hc : Qk (𝓡 n) 𝓘(ℝ, V) ∞ c c.source)
    (hi : Qk 𝓘(ℝ, V) (𝓡 n) ∞ c.symm c.target)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (x : ℝ → V) (P : ℝ → V →L[ℝ] V) {T : V}
    (ha : x a ∈ c.target) (hb : x b ∈ c.target) (hx : x t ∈ c.target)
    (hxd : Qh x T (Icc a b) t)
    (hPd : Qh P
      (-((axl D c (x t) T).comp (P t))) (Icc a b) t)
    {left right : V → V}
    (hl : Qo ℝ 2 left 0) (hr : Qo ℝ 2 right 0)
    (hl0 : left 0 = x a) (hr0 : right 0 = x b)
    (hl1 : fderiv ℝ left 0 = a • P a) (hr1 : fderiv ℝ right 0 = b • P b)
    (hl2 : ∀ v, (fderiv ℝ (fderiv ℝ left) 0 v) v =
      -axl D c (x a) (a • P a v) (a • P a v))
    (hr2 : ∀ v, (fderiv ℝ (fderiv ℝ right) 0 v) v =
      -axl D c (x b) (b • P b v) (b • P b v)) :
    let A : ℝ → V →L[ℝ] V := fun s => s • P s
    let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun s =>
      -(axl D c (x s)).bilinearComp (A s) (A s)
    let F := daQ a b x A B left right
    let W : V → V := fun z => derivWithin (fun s => F s z) (Icc a b) t
    let e : V → ℝ := fun z => aIf g c (F t z) (W z) (W z)
    let S := mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (x t)
    Qo ℝ 2 e 0 ∧ e 0 = aIf g c (x t) T T ∧
      (∀ v, fderiv ℝ e 0 v = 2 * aIf g c (x t) (P t v) T) ∧
      ∀ v, (fderiv ℝ (fderiv ℝ e) 0 v) v =
        2 * (aIf g c (x t) (P t v) (P t v) -
          D.jW (c.symm (x t)) (S T) (S (t • P t v))
            (S T) (S (t • P t v))) := by
  let Γ := axl D c
  let A : ℝ → V →L[ℝ] V := fun s => s • P s
  let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun s =>
    -(Γ (x s)).bilinearComp (A s) (A s)
  let F := daQ a b x A B left right
  let W : V → V := fun z => derivWithin (fun s => F s z) (Icc a b) t
  let J : V →L[ℝ] V := P t - (Γ (x t) T).comp (A t)
  let H := fderiv ℝ Γ (x t) T
  let B1 := -H.bilinearComp (A t) (A t) -
    (Γ (x t)).bilinearComp J (A t) - (Γ (x t)).bilinearComp (A t) J
  have hA : Qh A J (Icc a b) t := by
    have h := (hasDerivWithinAt_id t (Icc a b)).smul hPd
    apply h.congr_deriv
    ext v : 1
    simp only [J, A, Γ, id_eq, one_smul, add_apply, sub_apply, neg_apply,
      smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_neg]
    abel
  have hΓ : Je ℝ Γ (x t) :=
    ((d5L D hc hi).contDiffAt
      (c.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hG : Qh (fun s => Γ (x s)) H (Icc a b) t :=
    uYD (Y := V →L[ℝ] V →L[ℝ] V) (G := Γ) hΓ hxd
  have hB : Qh B B1 (Icc a b) t := uYF hG hA
  let q : ℝ → V → V := fun s => bdM (x s) (A s) (B s)
  let l : V → V := fun z => left z - q a z
  let r : V → V := fun z => right z - q b z
  have hq (s : ℝ) := oLC (x s) (A s) (B s)
  have hlc : Qo ℝ 2 l 0 := hl.sub (hq a).1
  have hrc : Qo ℝ 2 r 0 := hr.sub (hq b).1
  have hlv : l 0 = 0 := by simp [l, q, bdM, hl0]
  have hrv : r 0 = 0 := by simp [r, q, bdM, hr0]
  have hld : Jd l (0 : V →L[ℝ] V) 0 := by
    have hqa : Jd (q a) (A a) 0 := by
      simpa only [q, (hq a).2.2.1] using
        ((hq a).1.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [l, hl1, A, sub_self] using!
      (hl.differentiableAt (by norm_num)).hasFDerivAt.sub hqa
  have hrd : Jd r (0 : V →L[ℝ] V) 0 := by
    have hqb : Jd (q b) (A b) 0 := by
      simpa only [q, (hq b).2.2.1] using
        ((hq b).1.differentiableAt (by norm_num)).hasFDerivAt
    simpa only [r, hr1, A, sub_self] using!
      (hr.differentiableAt (by norm_num)).hasFDerivAt.sub hqb
  have hlh (v : V) : (fderiv ℝ (fderiv ℝ l) 0 v) v = 0 := by
    change (fderiv ℝ (fderiv ℝ (left - bdM (x a) (A a) (B a))) 0 v) v = 0
    rw [ljo hl (hq a).1 v, hl2, (hq a).2.2.2]
    simp only [B, Γ, A, neg_apply, ContinuousLinearMap.bilinearComp_apply,
      smul_apply, sub_self]
  have hrh (v : V) : (fderiv ℝ (fderiv ℝ r) 0 v) v = 0 := by
    change (fderiv ℝ (fderiv ℝ (right - bdM (x b) (A b) (B b))) 0 v) v = 0
    rw [ljo hr (hq b).1 v, hr2, (hq b).2.2.2]
    simp only [B, Γ, A, neg_apply, ContinuousLinearMap.bilinearComp_apply,
      smul_apply, sub_self]
  have hFc : Qo ℝ 2 (F t) 0 :=
    ((hq t).1.add (hlc.const_smul ((b - t) / (b - a)))).add
      (hrc.const_smul ((t - a) / (b - a)))
  have hF0 : F t 0 = x t := by
    change q t 0 + ((b - t) / (b - a)) • l 0 +
      ((t - a) / (b - a)) • r 0 = x t
    simp only [q, (hq t).2.1, hlv, hrv, smul_zero, add_zero]
  have hF1 : fderiv ℝ (F t) 0 = A t := by
    have h := (((hq t).1.differentiableAt (by norm_num)).hasFDerivAt.add
      (hld.const_smul ((b - t) / (b - a)))).add
        (hrd.const_smul ((t - a) / (b - a)))
    simpa only [(hq t).2.2.1, smul_zero, add_zero] using! h.fderiv
  have hF2 (v : V) : (fderiv ℝ (fderiv ℝ (F t)) 0 v) v =
      -Γ (x t) (A t v) (A t v) := by
    change (fderiv ℝ (fderiv ℝ
      (bdM (x t) (A t) (B t) +
        ((b - t) / (b - a)) • l + ((t - a) / (b - a)) • r)) 0 v) v = _
    rw [ljn
      (f := bdM (x t) (A t) (B t) + ((b - t) / (b - a)) • l)
      (h := ((t - a) / (b - a)) • r)
      ((hq t).1.add (hlc.const_smul ((b - t) / (b - a))))
      (hrc.const_smul ((t - a) / (b - a))) v,
      ljn (f := bdM (x t) (A t) (B t))
        (h := ((b - t) / (b - a)) • l)
        (hq t).1 (hlc.const_smul ((b - t) / (b - a))) v,
      ljp hlc, ljp hrc, hlh, hrh,
      (hq t).2.2.2]
    simp only [B, neg_apply, ContinuousLinearMap.bilinearComp_apply, smul_zero, add_zero]
  have aTi : W = fun z => bdM T J B1 z + (b - a)⁻¹ • (r z - l z) := by
    funext z
    exact (oKL a b t z x A B left right
      T J B1 hxd hA hB).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
  have hQ := oLC T J B1
  have hWc : Qo ℝ 2 W 0 := by
    rw [aTi]
    exact hQ.1.add ((hrc.sub hlc).const_smul _)
  have hW0 : W 0 = T := by
    rw [aTi]
    simp only [hQ.2.1, hrv, hlv, sub_self, smul_zero, add_zero]
  have hW1 : fderiv ℝ W 0 = J := by
    rw [aTi]
    have h := (hQ.1.differentiableAt (by norm_num)).hasFDerivAt.add
      ((hrd.sub hld).const_smul (b - a)⁻¹)
    simpa only [hQ.2.2.1, sub_self, smul_zero, add_zero] using! h.fderiv
  have hW2 (v : V) : (fderiv ℝ (fderiv ℝ W) 0 v) v =
      -(fderiv ℝ Γ (x t) T) (A t v) (A t v) -
        (2 : ℝ) • Γ (x t) (fderiv ℝ W 0 v) (A t v) := by
    have hdiag : (fderiv ℝ (fderiv ℝ W) 0 v) v = B1 v v := by
      rw [aTi]
      change (fderiv ℝ (fderiv ℝ
        (bdM T J B1 + (b - a)⁻¹ • (r - l))) 0 v) v = B1 v v
      rw [ljn (f := bdM T J B1)
          (h := (b - a)⁻¹ • (r - l)) hQ.1 ((hrc.sub hlc).const_smul (b - a)⁻¹) v,
        ljp (f := r - l) (hrc.sub hlc),
        ljo hrc hlc,
        hrh, hlh, hQ.2.2.2]
      simp only [sub_self, smul_zero, add_zero]
    rw [hdiag, hW1]
    simp only [B1, H, sub_apply, neg_apply, ContinuousLinearMap.bilinearComp_apply]
    rw [gwH D hc hi hx (A t v) (J v)]
    module
  have hd := uYG D hc hi hx hFc hWc hF0 hW0 hF1 hW1 hF2 hW2
  refine ⟨hd.1, ?_, hd.2.1, ?_⟩
  · change aIf g c (F t 0) (W 0) (W 0) = _
    rw [hF0, hW0]
  · simpa only [A, smul_apply] using! hd.2.2
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem bsN {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M}
    {Y Z : (r : ℝ) → Qc (𝓡 n) (γ r)} {x : ℝ}
    (h : ∀ᶠ r in 𝓝 x, Y r = Z r) :
    adf D γ Y x =
      adf D γ Z x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (γ x)
  have hx : Y x = Z x := h.self_of_nhds
  have heq : (fun r ↦ (e ⟨γ r, Y r⟩).2) =ᶠ[𝓝 x]
      (fun r ↦ (e ⟨γ r, Z r⟩).2) := by
    filter_upwards [h] with r hr
    rw [hr]
  change e.symmL ℝ (γ x) (deriv (fun r ↦ (e ⟨γ r, Y r⟩).2) x) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y x))
        (γ x) (jV γ x) = _
  rw [heq.deriv_eq, hx]
  rfl
theorem dy2 {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M}
    {Y : (r : ℝ) → Qc (𝓡 n) (γ r)} {f : ℝ → ℝ}
    {x f' : ℝ} (hf : Qm f f' x)
    (hY : MDifferentiableAt (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun r ↦ (⟨γ r, Y r⟩ : TangentBundle (𝓡 n) M)) x) :
    adf D γ (fun r ↦ f r • Y r) x =
      f' • Y x + f x • adf D γ Y x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (γ x)
  have hp : γ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ x)
  let y : ℝ → Qa ℝ (Fin n) := fun r ↦ (e ⟨γ r, Y r⟩).2
  rw [mdifferentiableAt_totalSpace] at hY
  have hy : Je ℝ y x := hY.2.differentiableAt
  have iJ : ∀ᶠ r in 𝓝 x, γ r ∈ e.baseSet :=
    hY.1.continuousAt (e.open_baseSet.mem_nhds hp)
  have heq : (fun r ↦ (e ⟨γ r, f r • Y r⟩).2) =ᶠ[𝓝 x]
      (fun r ↦ f r • y r) := by
    filter_upwards [iJ] with r hr
    change (e ⟨γ r, f r • Y r⟩).2 = f r • (e ⟨γ r, Y r⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_smul]
  have hd : deriv (fun r ↦ (e ⟨γ r, f r • Y r⟩).2) x =
      f' • y x + f x • deriv y x := by
    rw [heq.deriv_eq, deriv_fun_smul hf.differentiableAt hy, hf.deriv, add_comm]
  have hrep : e.symmL ℝ (γ x) (y x) = Y x := by
    change e.symmL ℝ (γ x) (e ⟨γ x, Y x⟩).2 = Y x
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.symmL_continuousLinearMapAt hp _
  let A := PoincareMT.aaE.Variation.Geometry.bsW D (γ x) (jV γ x)
  change e.symmL ℝ (γ x) (deriv (fun r ↦ (e ⟨γ r, f r • Y r⟩).2) x) +
      A (f x • Y x) =
    f' • Y x + f x • (e.symmL ℝ (γ x) (deriv y x) + A (Y x))
  rw [hd, map_add, map_smul, map_smul, map_smul, hrep, smul_add, add_assoc]
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem length_nonneg (t : ℝ) : 0 ≤ aik F c t := by
  exact intervalIntegral.integral_nonneg_of_forall
    (by unfold c9; positivity) (aPJ F c t)
theorem k1Y {ε t : ℝ} (hε : 0 ≤ ε)
    (hv : Qr (oc F c t) MeasureTheory.volume 0 c9)
    (hk : Qr (fun x ↦ ah2 F c t x * oc F c t x)
      MeasureTheory.volume 0 c9)
    (hh : Qr
      (fun x ↦ ati F c ε t x * oc F c t x)
      MeasureTheory.volume 0 c9) :
    0 ≤ cfE F c ε t - aDk F c t ∧
      cfE F c ε t - aDk F c t ≤
        ε * aik F c t := by
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have hdiff : cfE F c ε t - aDk F c t =
      ∫ x in (0 : ℝ)..c9,
        ati F c ε t x * oc F c t x -
          ah2 F c t x * oc F c t x :=
    (intervalIntegral.integral_sub hh hk).symm
  rw [hdiff]
  constructor
  · apply intervalIntegral.integral_nonneg_of_forall p8
    intro x
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (fIA F c ε t x) (aPJ F c t x))
  · calc
      _ ≤ ∫ x in (0 : ℝ)..c9, ε * oc F c t x := by
        apply intervalIntegral.integral_mono_on p8 (hh.sub hk) (hv.const_mul ε)
        intro x _
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right
          (k1j F c hε t x) (aPJ F c t x)
      _ = ε * aik F c t := intervalIntegral.integral_const_mul _ _
end PoincareMT.oY
end
section
universe u
namespace PoincareMT
namespace gxe
def u3X (l8 : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
    ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
      ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
        ∀ F : uO.{u},
          dnj F →
          ∀ t, t ∈ F.interval → ∀ x : (F.slice t).carrier,
            D₀ ≤ F.scalar ⟨t, x⟩ →
            c0I F epsilon C t x →
            esL F A D t x
abbrev lku : Prop := esw.{u}
theorem lku.u3Y (P : lku.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      u3X.{u} l8 := by
  obtain ⟨l8, hpos, cQ, _, hdense⟩ := P.bounds
  exact ⟨l8, hpos, cQ, hdense⟩
end gxe
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (jPC)
end PoincareMT.M04
end
