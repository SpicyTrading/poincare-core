/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part043
import PoincareCore.Part041
import PoincareCore.Part042
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContinuousWithinAt
local notation:max "Qp" => ContDiffWithinAt
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => MeasurableSpace
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => ContDiffOn
local notation:max "Qv" => HasDerivWithinAt
local notation:max "Qw" => ContMDiffWithinAt
local notation:max "Qx" => IsContinuousRiemannianBundle
local notation:max "Qy" => Diffeomorph
local notation:max "Qz" => BorelSpace
local notation:max "Ja" => Continuous
local notation:max "Jb" => PartialDiffeomorph
local notation:max "Jc" => ContinuousAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
namespace ae2
private theorem pdW {U : Set M} (T : ae2 U)
    {x : M} (hx : x ∈ U) {a : ℝ} (ha : (T.inverse x).2 = a) :
    x ∈ T.coordinate '' (univ ×ˢ ({a} : Set ℝ)) :=
  ⟨T.inverse x, ⟨mem_univ _, ha⟩, T.z7 hx⟩
private theorem pdX {U S : Set M} (T : ae2 U)
    (hS : IsPreconnected S) (hSU : S ⊆ U) {a : ℝ}
    (hdis : Disjoint S (T.coordinate '' (univ ×ˢ ({a} : Set ℝ))))
    {p : M} (hp : p ∈ S) (hpa : (T.inverse p).2 < a) :
    ∀ x ∈ S, (T.inverse x).2 < a := by
  intro x hx
  by_contra hxa
  obtain ⟨y, hy, hya⟩ := hS.intermediate_value hp hx
    (T.yF.continuousOn.snd.mono hSU) ⟨hpa.le, le_of_not_gt hxa⟩
  exact disjoint_left.mp hdis hy (T.pdW (hSU hy) hya)
private theorem pdY {U S : Set M} (T : ae2 U)
    (hS : IsPreconnected S) (hSU : S ⊆ U) {a : ℝ}
    (hdis : Disjoint S (T.coordinate '' (univ ×ˢ ({a} : Set ℝ))))
    {p : M} (hp : p ∈ S) (hpa : a < (T.inverse p).2) :
    ∀ x ∈ S, a < (T.inverse x).2 := by
  intro x hx
  by_contra hxa
  obtain ⟨y, hy, hya⟩ := hS.intermediate_value hx hp
    (T.yF.continuousOn.snd.mono hSU) ⟨le_of_not_gt hxa, hpa.le⟩
  exact disjoint_left.mp hdis hy (T.pdW (hSU hy) hya)
private theorem wdv {U K : Set M}
    (T : ae2 U) (hK : Qm K) (hKU : K ⊆ U)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ U, (T.inverse x).2 < a ∧ x ∉ K := by
  obtain ⟨b, hb, hdis, _⟩ := T.cSx hK hKU
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  have hab : min a b ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min ha.1 hb.1, (min_le_left _ _).trans_lt ha.2⟩
  obtain ⟨x, hx⟩ := (T.bJe false hab).nonempty
  have hx' := (T.a3d false hab).mp hx
  refine ⟨x, hx'.1, hx'.2.trans_le (min_le_left _ _), ?_⟩
  exact fun h => disjoint_left.mp hdis
    ((T.a3d false hb').mpr ⟨hx'.1, hx'.2.trans_le (min_le_right _ _)⟩) h
private theorem wdw {U K : Set M}
    (T : ae2 U) (hK : Qm K) (hKU : K ⊆ U)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ U, a < (T.inverse x).2 ∧ x ∉ K := by
  obtain ⟨b, hb, _, hdis, _⟩ := T.cSx hK hKU
  have hb' : 1 - b ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hb.1, hb.2]
  have hab : max a (1 - b) ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.1.trans_le (le_max_left _ _), max_lt ha.2 hb'.2⟩
  obtain ⟨x, hx⟩ := (T.bJe true hab).nonempty
  have hx' := (T.a3d true hab).mp hx
  refine ⟨x, hx'.1, (le_max_left _ _).trans_lt hx'.2, ?_⟩
  exact fun h => disjoint_left.mp hdis
    ((T.a3d true hb').mpr ⟨hx'.1, (le_max_right _ _).trans_lt hx'.2⟩) h
private theorem wdx [T2Space M]
    {U V : Set M} (T : ae2 U) (W : ae2 V)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hK : Qm (U \ V)) : Disjoint (frontier V) U := by
  apply disjoint_left.mpr
  intro x hx hxU
  have hxnot : x ∉ V := (hV.frontier_eq ▸ hx).2
  have hxK : x ∈ U \ V := ⟨hxU, hxnot⟩
  obtain ⟨a, ha, hneg, hpos, _⟩ :=
    T.cSx hK sdiff_subset
  have bTa : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have gDd : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
  let l := a / 2
  let r := 1 - a / 2
  have hl : l ∈ Ioo (0 : ℝ) 1 := by dsimp [l]; constructor <;> linarith [ha.1, ha.2]
  have hr : r ∈ Ioo (0 : ℝ) 1 := by dsimp [r]; constructor <;> linarith [ha.1, ha.2]
  have hlr : l < r := by dsimp [l, r]; linarith [ha.2]
  let S := T.coordinate '' (univ ×ˢ ({l} : Set ℝ)) ∪
    T.coordinate '' (univ ×ˢ ({r} : Set ℝ))
  have hSc : Qm S := by
    apply IsCompact.union
    · simpa only [Icc_self] using T.aOz hl.1 hl.2
    · simpa only [Icc_self] using T.aOz hr.1 hr.2
  have hSV : S ⊆ V := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · have hz' : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
        exact ⟨mem_univ _, hz.2 ▸ hl⟩
      have hyU := T.dpf hz'
      by_contra hyV
      apply disjoint_left.mp hneg _ ⟨hyU, hyV⟩
      apply (T.a3d false bTa).mpr
      refine ⟨hyU, ?_⟩
      rw [T.tA hz', hz.2]
      dsimp [l]
      linarith [ha.1]
    · have hz' : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
        exact ⟨mem_univ _, hz.2 ▸ hr⟩
      have hyU := T.dpf hz'
      by_contra hyV
      apply disjoint_left.mp hpos _ ⟨hyU, hyV⟩
      apply (T.a3d true gDd).mpr
      refine ⟨hyU, ?_⟩
      rw [T.tA hz', hz.2]
      dsimp [r]
      linarith [ha.1]
  obtain ⟨b, hb, bl4, hbpos, hL, hcover⟩ :=
    W.cSx hSc hSV
  have cX8 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
  have in1 : 1 - b ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hb.1, hb.2]
  let L := W.coordinate '' (univ ×ˢ Icc b (1 - b))
  have hLV : L ⊆ V := W.eSt hb.1 in1.2
  have hLU : L ⊆ U := hLV.trans hVU
  have hKL : Qm ((U \ V) ∪ L) := hK.union hL
  have pdZ : (U \ V) ∪ L ⊆ U := union_subset sdiff_subset hLU
  obtain ⟨p, hpU, fS7, aKQ⟩ := T.wdv hKL pdZ hl
  obtain ⟨q, hqU, pd0, bDc⟩ := T.wdw hKL pdZ hr
  have hpV : p ∈ V := by by_contra h; exact aKQ (Or.inl ⟨hpU, h⟩)
  have hqV : q ∈ V := by by_contra h; exact bDc (Or.inl ⟨hqU, h⟩)
  have cQU : p ∈ W.tail false b ∪ W.tail true (1 - b) := by
    by_contra h
    exact aKQ (Or.inr (hcover ⟨hpV, h⟩))
  have eoJ : q ∈ W.tail false b ∪ W.tail true (1 - b) := by
    by_contra h
    exact bDc (Or.inr (hcover ⟨hqV, h⟩))
  have pd1 := T.pdX (p := p)
    (W.bJe false cX8).isPreconnected
    ((W.tail_subset false cX8).trans hVU) (bl4.mono_right subset_union_left)
  have pd2 := T.pdX (p := p)
    (W.bJe true in1).isPreconnected
    ((W.tail_subset true in1).trans hVU) (hbpos.mono_right subset_union_left)
  have wdy := T.pdY (p := q)
    (W.bJe false cX8).isPreconnected
    ((W.tail_subset false cX8).trans hVU) (bl4.mono_right subset_union_right)
  have wdz := T.pdY (p := q)
    (W.bJe true in1).isPreconnected
    ((W.tail_subset true in1).trans hVU) (hbpos.mono_right subset_union_right)
  have agG : ∀ y ∈ V, l < (T.inverse y).2 → (T.inverse y).2 < r → y ∈ L := by
    intro y hy hyl hyr
    apply hcover
    refine ⟨hy, ?_⟩
    rcases cQU with hp | hp <;> rcases eoJ with hq | hq
    · have h := pd1 hp fS7 q hq
      linarith
    · rintro (hy₀ | hy₁)
      · exact (pd1 hp fS7 y hy₀).not_gt hyl
      · exact (wdz hq pd0 y hy₁).not_gt hyr
    · rintro (hy₀ | hy₁)
      · exact (wdy hq pd0 y hy₀).not_gt hyr
      · exact (pd2 hp fS7 y hy₁).not_gt hyl
    · have h := pd2 hp fS7 q hq
      linarith
  have caF : l < (T.inverse x).2 := by
    have hxa : a ≤ (T.inverse x).2 := by
      by_contra h
      exact disjoint_left.mp hneg
        ((T.a3d false bTa).mpr ⟨hxU, lt_of_not_ge h⟩) hxK
    dsimp [l]
    linarith [ha.1]
  have cfY : (T.inverse x).2 < r := by
    have hxa : (T.inverse x).2 ≤ 1 - a := by
      by_contra h
      exact disjoint_left.mp hpos
        ((T.a3d true gDd).mpr ⟨hxU, lt_of_not_ge h⟩) hxK
    dsimp [r]
    linarith [ha.1]
  have hcont := T.yF.continuousOn.snd.continuousAt (hU.mem_nhds hxU)
  have hnhds : {y | l < (T.inverse y).2 ∧ (T.inverse y).2 < r} ∈ 𝓝 x :=
    hcont (isOpen_Ioo.mem_nhds ⟨caF, cfY⟩)
  have atQ : x ∉ L := fun h => hxnot (hLV h)
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff_nhds.mp hx.1 _
    (Filter.inter_mem hnhds (hL.isClosed.isOpen_compl.mem_nhds atQ))
  exact hy.2 (agG y hyV hy.1.1 hy.1.2)
theorem wdA [T2Space M]
    {U V : Set M} (T : ae2 U) (W : ae2 V)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hK : Qm (U \ V)) : V = U := by
  have hdis := T.wdx W hU hV hVU hK
  let : Qt U := isConnected_iff_connectedSpace.mp T.aNT
  obtain ⟨p, hp⟩ := W.aNT.nonempty
  have heq := (isClopen_preimage_val hV hdis).eq_univ ⟨⟨p, hVU hp⟩, hp⟩
  apply Subset.antisymm hVU
  intro x hx
  exact (show (⟨x, hx⟩ : U) ∈ Subtype.val ⁻¹' V from heq ▸ mem_univ _)
end ae2
theorem ae2.dcu {U : Set M}
    (T : ae2 U) : ¬ Qm U := by
  intro hU
  obtain ⟨a, ha, hdis, _⟩ := T.cSx hU Subset.rfl
  have bTa : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  obtain ⟨x, hx⟩ := (T.bJe false bTa).nonempty
  exact disjoint_left.mp hdis hx (T.tail_subset false bTa hx)
variable [Qf (𝓡 3) ∞ M] [Qs M] [Qz M]
  [T3Space M] {g : RiemannianMetric 3 M}
omit [Qs M] [Qz M] [T3Space M] in
theorem auu.wdB {X : Set M}
    (T : auu g X) (hcompact : Qm (univ : Set M)) :
    ¬ univ ⊆ T.carrier := by
  intro oL
  exact T.cylinder.dcu
    (Set.eq_univ_of_univ_subset oL ▸ hcompact)
theorem aKh.dcu
    (T : aKh g) : ¬ Qm T.carrier := by
  intro hcompact
  have hK : Qm (T.iG.carrier \ (T.cap.carrier ∩ T.iG.carrier)) := by
    convert hcompact.inter_right T.cap.rO.isClosed_compl using 1
    ext x
    rw [T.aCZ_union]
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  have kL := T.iG.cylinder.wdA
    T.aJb.b1q T.iG.rO
    (T.cap.rO.inter T.iG.rO) inter_subset_right hK
  have ajU : T.iG.carrier ⊆ T.cap.carrier := by
    intro x hx
    exact ((Set.ext_iff.mp kL x).mpr hx).1
  have o7 : T.carrier = T.cap.carrier := by
    rw [T.aCZ_union, union_eq_left.mpr ajU]
  exact T.cap.dcu (o7 ▸ hcompact)
theorem fjI.pdw
    {epsilon C : ℝ} (conclusion : fjI g epsilon C)
    (hcompact : Qm (univ : Set M)) :
    (∃ kind : bay,
      Nonempty (aDp kind (univ : Set M)) ∧
      Nonempty (in0 g epsilon C (univ : Set M))) ∨
    (∃ T : bW5 g (univ : Set M),
      T.epsilon = epsilon ∧ T.carrier = univ) := by
  cases conclusion with
  | closed Y kind component whole shape =>
      have hY := Set.eq_univ_of_univ_subset whole
      subst Y
      exact Or.inl ⟨kind, ⟨component⟩, ⟨shape⟩⟩
  | noncompact certificate =>
      rcases certificate.shape with ⟨cap, o7, hepsilon, hconstant, ayi⟩ |
        ⟨T, o7, hepsilon, ajU, hconstant, ayi⟩
      · have oL := o7.trans (Set.eq_univ_of_univ_subset certificate.whole)
        exact (cap.dcu (oL ▸ hcompact)).elim
      · have oL := o7.trans (Set.eq_univ_of_univ_subset certificate.whole)
        exact (T.dcu (oL ▸ hcompact)).elim
  | iG T hepsilon o7 =>
      exact (T.wdB hcompact (by rw [o7])).elim
  | fibration T hepsilon o7 =>
      exact Or.inr ⟨T, hepsilon, o7⟩
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
namespace bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem fSf (F : bY n M J)
    {f : ℝ × Qa ℝ (Fin n) → M}
    {p : ℝ × Qa ℝ (Fin n)} (hJ : J ∈ 𝓝 p.1)
    (hf : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f p)
    (v w : ℝ × Qa ℝ (Fin n)) :
    Qq ℝ ∞ (fun z => (F.metric z.1).inner (f z)
      (mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z v)
      (mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z w)) p := by
  have hdom : J ×ˢ (univ : Set M) ∈ 𝓝 (p.1, f p) :=
    prod_mem_nhds hJ (Filter.univ_mem)
  have hfst : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => z.1) p :=
    contDiffAt_fst.contMDiffAt
  have hg := (F.smooth.contMDiffAt hdom).comp p (hfst.prodMk hf)
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (RiemannianMetric.ceO hf v)
    (RiemannianMetric.ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
end bY
namespace d5
theorem eyJ {n : ℕ} (C : d5 n)
    (g : C.metric) (q : C.carrier) (a b : Fin n) (t : ℝ)
    (y : Qa ℝ (Fin n))
    (hy :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      y ∈ (extChartAt (𝓡 n) q).target) :
    Qq ℝ ∞ (fun z => C.ahT q
      (fun _ x v w => C.aGK g x v w) a b (t, z)) y := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
    (extChartAt_target_mem_nhds' hy)
  exact g.faQ hc
    (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)
end d5
namespace anZ
theorem eyJ
    {n : ℕ} {T' T : ℝ} {C : d5 n} (F : anZ n T' T C)
    (q : C.carrier) (a b : Fin n) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Qq ℝ ∞ (C.ahT q
      (fun t x v w => C.aGK (F.w9 t) x v w) a b) p := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  let f : ℝ × Qa ℝ (Fin n) → C.carrier := fun z => c.symm z.2
  have hf {z : ℝ × Qa ℝ (Fin n)} (hz : z.2 ∈ c.target) :
      Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z := by
    have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
    exact hc.comp z contDiffAt_snd.contMDiffAt
  apply (F.flow.fSf (isOpen_Ioo.mem_nhds ht)
    (hf hp) (0, EuclideanSpace.basisFun (Fin n) ℝ a)
      (0, EuclideanSpace.basisFun (Fin n) ℝ b)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp)]
    with z hz
  have ha := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp))
    (EuclideanSpace.basisFun (Fin n) ℝ a)
  have hb := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp))
    (EuclideanSpace.basisFun (Fin n) ℝ b)
  rw [← ha, ← hb]
  rfl
end anZ
namespace aNa
theorem j0f
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U)
    (q : C.carrier) (a b : Fin n) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    Qq ℝ ∞ (C.ahT q (aL1 F G e) a b) p := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  let c := extChartAt (𝓡 n) q
  let f : ℝ × Qa ℝ (Fin n) → D.carrier :=
    fun z => (e.toFun (z.1, c.symm z.2)).2
  have hc {y : Qa ℝ (Fin n)} (hy : y ∈ c.target) :
      Qh (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hf {z : ℝ × Qa ℝ (Fin n)}
      (hz : z.1 ∈ Ioo T' T ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U) :
      Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z := by
    have hfst : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × Qa ℝ (Fin n) => z.1) z :=
      contDiffAt_fst.contMDiffAt
    have hsnd : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
        (fun z : ℝ × Qa ℝ (Fin n) => z.2) z :=
      contDiffAt_snd.contMDiffAt
    exact ((e.cuy.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds
      ⟨hz.1, hz.2.2⟩)).comp z (hfst.prodMk ((hc hz.2.1).comp z hsnd))).snd
  have hd {z : ℝ × Qa ℝ (Fin n)}
      (hz : z.1 ∈ Ioo T' T ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U)
      (v : Qa ℝ (Fin n)) :
      mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z (0, v) =
        mfderiv (𝓡 n) (𝓡 n) (fun x => (e.toFun (z.1, x)).2) (c.symm z.2)
          (mfderiv (𝓡 n) (𝓡 n) c.symm z.2 v) := by
    rw [← RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp))]
    exact congrArg (fun A => A v) (mfderiv_comp z.2
      ((e.aVQ hU hz.1 hz.2.2).mdifferentiableAt (by simp))
      ((hc hz.2.1).mdifferentiableAt (by simp)))
  have hnhds : ∀ᶠ z : ℝ × Qa ℝ (Fin n) in 𝓝 p,
      z.1 ∈ Ioo T' T ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ U := by
    have h₁ := continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
    have h₂ := continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp.1)
    have h₃ := ((hc hp.1).continuousAt.comp continuousAt_snd).preimage_mem_nhds
      (hU.mem_nhds hp.2)
    exact Filter.inter_mem h₁ (Filter.inter_mem h₂ h₃)
  apply (G.flow.fSf (isOpen_Ioo.mem_nhds ht)
    (hf ⟨ht, hp⟩) (0, EuclideanSpace.basisFun (Fin n) ℝ a)
      (0, EuclideanSpace.basisFun (Fin n) ℝ b)).congr_of_eventuallyEq
  filter_upwards [hnhds] with z hz
  dsimp [d5.ahT, aL1]
  rw [hd hz, hd hz]
  rfl
end aNa
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem auQ (G : adL S) :
    Monotone G.exhaustion :=
  monotone_nat_of_le_succ G.aM9
theorem aoZ (G : adL S)
    {K : Set G.f9.carrier}
    (hK : @IsCompact G.f9.carrier G.f9.topologicalSpace K) :
    ∃ j, K ⊆ G.exhaustion j := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  exact hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) G.auQ.directed_le
theorem mft (G : adL S)
    {s : ℝ} (hs : s ∈ Ioo T' T) {γ : ℝ → G.f9.carrier}
    (hγ :
      letI : Qc G.f9.carrier := G.f9.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      letI : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
      Qn (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    ∀ᶠ k : ℕ in atTop,
      letI : Qc G.f9.carrier := G.f9.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      letI : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
      let C := S.carrier (G.subsequence k)
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
      ((S.flow (G.subsequence k)).w9 s).pathELength
          (fun u ↦ ((G.embedding k).toFun (s, γ u)).2) 0 1 ≤
        ENNReal.ofReal (Real.sqrt 2) * (G.m4.w9 s).pathELength γ 0 1 := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let K := γ '' Icc (0 : ℝ) 1
  have hK : Qm K := isCompact_Icc.image hγ.continuous
  obtain ⟨j, hj⟩ := G.aoZ hK
  obtain ⟨N, hjN, hN⟩ := G.b12 j K {s} hK hj
    isCompact_singleton (singleton_subset_iff.mpr hs) 1 zero_lt_one
  filter_upwards [eventually_ge_atTop N] with k hk
  let C := S.carrier (G.subsequence k)
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  apply (G.embedding k).zmU
  intro u hu
  have hγu : γ u ∈ G.exhaustion k :=
    G.auQ (hjN.trans hk) (hj (mem_image_of_mem γ hu))
  have he := (G.embedding k).aVQ (G.ae9 k) hs hγu
  have hchain :
      mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
          (fun z ↦ ((G.embedding k).toFun (s, γ z)).2) u 1 =
        mfderiv (𝓡 n) (𝓡 n) (fun y ↦ ((G.embedding k).toFun (s, y)).2) (γ u)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1) :=
    mfderiv_comp_apply u (he.mdifferentiableAt (by simp))
      (hγ.mdifferentiable (by simp) u) (1 : ℝ)
  have hsq := G.zmT j k hs
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)
    (hN k hk s (mem_singleton s) (γ u) (mem_image_of_mem γ hu))
  change Real.sqrt _ ≤ Real.sqrt 2 * Real.sqrt _
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  rw [hchain]
  exact hsq
theorem lHl (G : adL S)
    (hT : T' < 0 ∧ 0 < T) {s A : ℝ} (hs : s ∈ Ioo T' T)
    {x : G.f9.carrier} (hx : x ∈ G.m4.awj s A) :
    ∀ᶠ k : ℕ in atTop,
      ((G.embedding k).toFun (s, x)).2 ∈ (S.flow (G.subsequence k)).awj s (2 * A) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : G.f9.carrier → Type _) :=
    ⟨(G.m4.w9 s).toRiemannianMetric⟩
  let : ∀ x : G.f9.carrier, ENormSMulClass ℝ (Qb (𝓡 n) x) :=
    fun _ ↦ inferInstance
  change Manifold.riemannianEDist (𝓡 n) G.m4.base x < ENNReal.ofReal A at hx
  obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hx
      (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_Icc.image hγ.continuous)
  filter_upwards [G.mft hs hγ, eventually_ge_atTop j] with k hk hjk
  let C := S.carrier (G.subsequence k)
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let η : ℝ → C.carrier := fun u ↦ ((G.embedding k).toFun (s, γ u)).2
  have hη : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 η (Icc 0 1) := by
    intro u hu
    have hγu := G.auQ hjk (hj (mem_image_of_mem γ hu))
    exact (((G.embedding k).aVQ (G.ae9 k) hs hγu).of_le
      (by simp) |>.comp u hγ.contMDiffAt).contMDiffWithinAt
  have hη0 : η 0 = (S.flow (G.subsequence k)).base := by
    simpa only [η, hγ0] using congrArg Prod.snd (G.iCF hT k hs)
  have hη1 : η 1 = ((G.embedding k).toFun (s, x)).2 := by simp only [η, hγ1]
  have hdist : ((S.flow (G.subsequence k)).w9 s).edist
      (S.flow (G.subsequence k)).base ((G.embedding k).toFun (s, x)).2 ≤
      ((S.flow (G.subsequence k)).w9 s).pathELength η 0 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
      ⟨((S.flow (G.subsequence k)).w9 s).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hη hη0 hη1 zero_le_one
  have yT : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have mfu : Real.sqrt 2 ≤ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  change _ < ENNReal.ofReal (2 * A)
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 2) * (G.m4.w9 s).pathELength γ 0 1 :=
      hdist.trans hk
    _ < ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal A :=
      (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr yT))
        ENNReal.ofReal_ne_top) uj
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal A :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal mfu) le_rfl
    _ = ENNReal.ofReal (2 * A) := (ENNReal.ofReal_mul (by norm_num)).symm
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
  {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
theorem iCz
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T) :
    @IsOpen D.carrier D.topologicalSpace ((fun y ↦ (e.toFun (t, y)).2) '' U) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  rw [← Poincare.bVy
    (e.aVQ hU ht hx) (e.dcy hU ht hx)]
  exact image_mem_map (hU.mem_nhds hx)
theorem cBx
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T)
    {x : C.carrier} (hx : x ∈ U) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    Qh (𝓡 n) (𝓡 n) ∞ (fun y ↦ (e.inverse (t, y)).2)
      (e.toFun (t, x)).2 := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  let f : C.carrier → D.carrier := fun y ↦ (e.toFun (t, y)).2
  have hmaps : MapsTo (fun y : D.carrier ↦ (t, y)) (f '' U)
      (e.toFun '' (Ioo T' T ×ˢ U)) := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨ht, hz⟩, Prod.ext (e.bv0 t z) rfl⟩
  have hs := e.cBr.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn hmaps
  exact (hs (f x) (mem_image_of_mem f hx)).snd.contMDiffAt
    ((e.iCz hU ht).mem_nhds (mem_image_of_mem f hx))
end PoincareMT.aNa
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem oPq
    {ι : Type*} {X : ι → Type*} [∀ i, Qc (X i)]
    [∀ i, LocallyConnectedSpace (X i)] (O : Poincare.Gluing.avO X) :
    LocallyConnectedSpace (Quotient O.setoid) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro q U hU
  induction q using Quotient.inductionOn with
  | h q =>
    have hpre : O.include q.1 ⁻¹' U ∈ 𝓝 q.2 :=
      (O.buM q.1).continuous.continuousAt.preimage_mem_nhds hU
    obtain ⟨V, ⟨hV, hqV, hVc⟩, hVU⟩ :=
      (LocallyConnectedSpace.open_connected_basis q.2).mem_iff.mp hpre
    exact ⟨O.include q.1 '' V, image_subset_iff.mpr hVU,
      O.gM9 q.1 V hV, mem_image_of_mem _ hqV,
      hVc.image _ (O.buM q.1).continuous.continuousOn⟩
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
include hD
theorem oPx
    {i j : ι} {K : Set (X i)} {S : Set (X j)}
    (hK : Qm K) (hS : Qm S)
    (hzero : ∀ x ∈ K, ∀ y ∈ S, D i j (x, y) ≠ 0) :
    ∀ᶠ k in atTop, Disjoint (e k i '' K) (e k j '' S) := by
  by_cases hne : (K ×ˢ S).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hK.prod hS).exists_isMinOn hne (D i j).continuous.continuousOn
    have hpoint := fun i j x y =>
      (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
    have hpos : 0 < D i j p := lt_of_le_of_ne
      (nonneg hpoint i j p.1 p.2) (hzero p.1 hp.1 p.2 hp.2).symm
    filter_upwards [ips hD
      (K ×ˢ S) (hK.prod hS) hpos] with k hk
    rw [disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have h := hk (x, y) ⟨hx, hy⟩
    rw [heq, dist_self, zero_sub, abs_neg, abs_of_nonneg (nonneg hpoint i j x y)] at h
    exact (not_lt_of_ge (hmin ⟨hx, hy⟩)) h
  · have hempty : K = ∅ ∨ S = ∅ := by
      simpa only [prod_nonempty_iff, not_and_or, not_nonempty_iff_eq_empty] using hne
    rcases hempty with rfl | rfl <;> simp
theorem znj
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {i₀ : ι} (p : X i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ι, ∃ K : ∀ j, Set (X j),
      (∀ j ∈ s, Qm (K j)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    PreconnectedSpace (Quotient O.setoid) := by
  classical
  have hpoint := fun i j x y =>
    (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  have kL : ∀ S : Set (Quotient O.setoid), IsClopen S → O.include i₀ p ∈ S → S = univ := by
    intro S hS hp
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h q =>
      by_contra hq
      let R := max (D i₀ q.1 (p, q.2) + 1) 1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hqR : D i₀ q.1 (p, q.2) < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
      obtain ⟨s, K, hK, hcov⟩ := hcover R hR
      let A := fun i => K i ∩ O.include i ⁻¹' S
      let B := fun i => K i ∩ O.include i ⁻¹' Sᶜ
      have hA (i) (hi : i ∈ s) : Qm (A i) :=
        (hK i hi).inter_right (hS.isClosed.preimage (O.buM i).continuous)
      have hB (i) (hi : i ∈ s) : Qm (B i) :=
        (hK i hi).inter_right (hS.compl.isClosed.preimage (O.buM i).continuous)
      let a := fun k => ⋃ i ∈ s, e k i '' A i
      let b := fun k => ⋃ i ∈ s, e k i '' B i
      have hdisj : ∀ᶠ k in atTop, Disjoint (a k) (b k) := by
        have hh : ∀ i ∈ s, ∀ᶠ k in atTop, ∀ j ∈ s,
            Disjoint (e k i '' A i) (e k j '' B j) := by
          intro i hi
          apply s.eventually_all.mpr
          intro j hj
          apply oPx hD (hA i hi) (hB j hj)
          intro x hx y hy hzero
          have heq : O.include i x = O.include j y :=
            Quotient.sound ((hrel i j x y).mpr hzero)
          exact hy.2 (heq ▸ hx.2)
        filter_upwards [s.eventually_all.mpr hh] with k hk
        simp only [a, b, disjoint_iUnion_left, disjoint_iUnion_right]
        exact fun j hj i hi => hk i hi j hj
      have hnot (i : ι) (x : X i) (C : ∀ j, Set (X j))
          (hC : ∀ j ∈ s, Qm (C j))
          (hzero : ∀ j ∈ s, ∀ y ∈ C j, D i j (x, y) ≠ 0) :
          ∀ᶠ k in atTop, e k i x ∉ ⋃ j ∈ s, e k j '' C j := by
        apply not_frequently.mp
        intro hf
        simp only [mem_iUnion, exists_prop] at hf
        obtain ⟨j, hj, hfreq⟩ := s.frequently_exists.mp hf
        obtain ⟨y, hy, hz⟩ := llV hpoint L he (hC j hj) hfreq
        exact hzero j hj y hy hz
      have aSL : ∀ᶠ k in atTop, e k i₀ p ∉ b k := by
        apply hnot i₀ p B hB
        intro j _ y hy hz
        have heq : O.include i₀ p = O.include j y :=
          Quotient.sound ((hrel i₀ j p y).mpr hz)
        exact hy.2 (heq ▸ hp)
      have bEZ : ∀ᶠ k in atTop, e k q.1 q.2 ∉ a k := by
        apply hnot q.1 q.2 A hA
        intro j _ y hy hz
        have heq : O.include q.1 q.2 = O.include j y :=
          Quotient.sound ((hrel q.1 j q.2 y).mpr hz)
        apply hq
        change O.include q.1 q.2 ∈ S
        rw [heq]
        exact hy.2
      have aV6 : ∀ᶠ k in atTop, e k q.1 q.2 ∈ ball (e k i₀ p) R := by
        simpa only [mem_ball, dist_comm] using
          (hpoint i₀ q.1 p q.2).eventually (gt_mem_nhds hqR)
      obtain ⟨k, llW, llX, hpk, hqk, znk⟩ :=
        (hcov.and (hdisj.and (aSL.and (bEZ.and aV6)))).exists
      have hab : ball (e k i₀ p) R ⊆ a k ∪ b k := by
        intro z hz
        obtain ⟨i, hi, x, hx, rfl⟩ := by
          simpa only [mem_iUnion, exists_prop, mem_image] using llW hz
        by_cases hxS : O.include i x ∈ S
        · exact Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, x, ⟨hx, hxS⟩, rfl⟩⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, x, ⟨hx, hxS⟩, rfl⟩⟩)
      have idU : IsClosed (a k) :=
        (s.finite_toSet.isCompact_biUnion fun i hi =>
          (hA i hi).image (he k i).continuous).isClosed
      have idV : IsClosed (b k) :=
        (s.finite_toSet.isCompact_biUnion fun i hi =>
          (hB i hi).image (he k i).continuous).isClosed
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hconn k (e k i₀ p) R)
        (a k) (b k) idU idV hab
        (by rw [llX.inter_eq, inter_empty]) with ha | hb
      · exact hqk (ha znk)
      · exact hpk (hb (mem_ball_self hR))
  apply preconnectedSpace_iff_clopen.mpr
  intro S hS
  by_cases hp : O.include i₀ p ∈ S
  · exact Or.inr (kL S hS hp)
  · left
    have h := congrArg compl (kL Sᶜ hS.compl hp)
    simpa only [compl_compl, compl_univ] using h
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing
open scoped Topology Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
noncomputable def aeT {M : Type*} {i : ι} (e : Piece U i → M) :
    Qa ℝ (Fin n) → M :=
  e ∘ (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm
@[simp] theorem a6H {M : Type*} {i : ι}
    (e : Piece U i → M) (x : Piece U i) : aeT U hU e x = e x := by
  simp [aeT, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
variable {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
theorem caY {i : ι} {e : Piece U i → M}
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qn (𝓡 n) (𝓡 n) ∞ e) :
    Qd (𝓡 n) (𝓡 n) ∞ (aeT U hU e) (U i) := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hinv := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 n) (n := ∞)
    (hU i).isOpenEmbedding_subtypeVal
  exact he.comp_contMDiffOn (hinv.mono (by rintro x hx; exact ⟨⟨x, hx⟩, rfl⟩))
theorem qkr
    (g : RiemannianMetric n M) {i j : ι}
    {ei : Piece U i → M} {ej : Piece U j → M}
    (hei : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qn (𝓡 n) (𝓡 n) ∞ ei)
    (hej : letI := (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ ej)
    (hinj : Function.Injective ej) (hopen : IsOpen (range ej))
    (x : Piece U i) (hx : ei x ∈ range ej)
    (v w : Qa ℝ (Fin n)) :
    let f := azr U hU (fun y => Function.invFun ej (ei y))
    g.c7 (aeT U hU ej) (f x)
        (fderiv ℝ f x v) (fderiv ℝ f x w) =
      g.c7 (aeT U hU ei) x v w := by
  let : ∀ l, Qe (Qa ℝ (Fin n)) (Piece U l) :=
    fun l => (hU l).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ l, Qf (𝓡 n) ∞ (Piece U l) :=
    fun l => (hU l).isOpenEmbedding_subtypeVal.isManifold_singleton
  let f := azr U hU (fun y => Function.invFun ej (ei y))
  let p := aeT U hU ei
  let q := aeT U hU ej
  have hp : Qh (𝓡 n) (𝓡 n) ∞ p x :=
    (caY U hU hei).contMDiffAt ((hU i).mem_nhds x.property)
  have hx' : p x ∈ range ej := by simpa [p] using hx
  have iJ : ∀ᶠ y in 𝓝 (x : Qa ℝ (Fin n)), p y ∈ range ej :=
    hp.continuousAt.preimage_mem_nhds (hopen.mem_nhds hx')
  have hf : Qq ℝ ∞ f x := by
    have hi := (gD2 hej hinj).contMDiffAt
      (hopen.mem_nhds hx')
    have hv := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
      (hU j).isOpenEmbedding_subtypeVal
    exact ((hv _).comp _ (hi.comp _ hp)).contDiffAt
  have hfx : f x ∈ U j := by
    change Subtype.val (Function.invFun ej (ei _)) ∈ U j
    exact (Function.invFun ej (ei _)).property
  have hq : Qh (𝓡 n) (𝓡 n) ∞ q (f x) :=
    (caY U hU hej.contMDiff).contMDiffAt ((hU j).mem_nhds hfx)
  have heq : q ∘ f =ᶠ[𝓝 (x : Qa ℝ (Fin n))] p := by
    filter_upwards [iJ] with y hy
    change aeT U hU ej (Subtype.val (Function.invFun ej (p y))) = p y
    rw [a6H, Function.invFun_eq hy]
  have hd := mfderiv_comp (x : Qa ℝ (Fin n))
    (hq.mdifferentiableAt (by simp)) (hf.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hd
  change g.inner (q (f x))
      (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x v))
      (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x w)) =
    g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w)
  have hdv := congrArg (fun A => A v) hd
  have hdw := congrArg (fun A => A w) hd
  have hbase := congrArg (fun z : M => g.inner z
    (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x v))
    (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x w))) heq.self_of_nhds
  exact hbase.trans (congrArg₂ (fun a b : Qa ℝ (Fin n) =>
    g.inner (p x) a b) hdv.symm hdw.symm)
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aNa
theorem znX
    {n : ℕ} {T' T : ℝ} {C : d5 n} {D : ℕ → d5 n}
    (F : anZ n T' T C) (G : ∀ k, anZ n T' T (D k))
    (E : ℕ → Set C.carrier)
    (hE : ∀ k, @IsOpen C.carrier C.topologicalSpace (E k)) (a4k : Monotone E)
    (f : ∀ k, C.carrier → (D k).carrier)
    (hemb : ∀ k, letI : Qc C.carrier := C.topologicalSpace
      letI : Qc (D k).carrier := (D k).topologicalSpace
      Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hf : ∀ k, letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qc (D k).carrier := (D k).topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) (D k).carrier := (D k).chartedSpace
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    (qO :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
      letI : ∀ k, Qc (D k).carrier := fun k => (D k).topologicalSpace
      letI : ∀ k, Qe (Qa ℝ (Fin n)) (D k).carrier :=
        fun k => (D k).chartedSpace
      letI : ∀ k, Qf (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
      ∀ (q : C.carrier) (r : ℕ) (K : Set (ℝ × Qa ℝ (Fin n))),
        Qm K → K ⊆ Ioo T' T ×ˢ (extChartAt (𝓡 n) q).target →
        TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ r
            (fun z : ℝ × Qa ℝ (Fin n) =>
              ((G k).flow.metric z.1).c7
                (f k ∘ (extChartAt (𝓡 n) q).symm) z.2))
          (iteratedFDeriv ℝ r
            (fun z : ℝ × Qa ℝ (Fin n) =>
              (F.flow.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2))
          atTop K) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    ∀ (q : C.carrier) (j r : ℕ) (K : Set (ℝ × Qa ℝ (Fin n))),
      Qm K →
      K ⊆ {p | p.1 ∈ Ioo T' T ∧ p.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm p.2 ∈ E j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin n, ∀ p ∈ K,
          ‖bUm r
              (C.ahT q
                (aL1 F (G k)
                  (cvw F (G k) (hE k) (f k) (hemb k) (hf k) (Ioo T' T))) a b) K p -
            bUm r
              (C.ahT q
                (fun t x v w => C.aGK (F.w9 t) x v w) a b) K p‖ < ε := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : ∀ k, Qc (D k).carrier := fun k => (D k).topologicalSpace
  let : ∀ k, Qe (Qa ℝ (Fin n)) (D k).carrier :=
    fun k => (D k).chartedSpace
  let : ∀ k, Qf (𝓡 n) ∞ (D k).carrier := fun k => (D k).isManifold
  intro q j r K hK hKU ε hε
  let c := extChartAt (𝓡 n) q
  let W := Ioo T' T ×ˢ (c.target ∩ c.symm ⁻¹' E j)
  have hW : IsOpen W := isOpen_Ioo.prod
    ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (hE j))
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ c.target) :
      Qh (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hlim : Qu ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (F.flow.metric z.1).c7 c.symm z.2) W := by
    intro z hz
    exact (F.flow.smooth.cbK
      isOpen_Ioo (hc z.2 hz.2.1) hz.1).contDiffWithinAt
  have hlocal : ∀ z ∈ W, ∃ V, IsOpen V ∧ z ∈ V ∧
      ∀ᶠ k in atTop, Qu ℝ ∞
        (fun p : ℝ × Qa ℝ (Fin n) =>
          ((G k).flow.metric p.1).c7 (f k ∘ c.symm) p.2) V := by
    intro z hz
    refine ⟨W, hW, hz, ?_⟩
    filter_upwards [eventually_ge_atTop j] with k hjk p hp
    exact ((G k).flow.smooth.cbK isOpen_Ioo
      (((hf k) ⟨c.symm p.2, a4k hjk hp.2.2⟩).contMDiffAt.comp p.2
        (hc p.2 hp.2.1)) hp.1).contDiffWithinAt
  have hscalar (a b : Fin n) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r
        (C.ahT q
          (aL1 F (G k)
            (cvw F (G k) (hE k) (f k) (hemb k) (hf k) (Ioo T' T))) a b))
      (iteratedFDeriv ℝ r
        (C.ahT q
          (fun t x v w => C.aGK (F.w9 t) x v w) a b)) atTop K := by
    let L : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
        (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.basisFun (Fin n) ℝ a))
    have h := (Poincare.Analysis.Calculus.eSh
      L hW hlim hlocal (fun m A hA hAW =>
        qO q m A hA (fun z hz => ⟨(hAW hz).1, (hAW hz).2.1⟩))).2 r K hK hKU
    apply (h.congr ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop j] with k hjk p hp
      exact (znY F (G k)
        (hE k) (f k) (hemb k) (hf k) (Ioo T' T) q a b r p
        ⟨(hKU hp).2.1, a4k hjk (hKU hp).2.2⟩).symm
    · intro p hp
      rfl
  have mdf : ∀ᶠ k in atTop, ∀ a b : Fin n, ∀ p ∈ K,
      ‖bUm r
          (C.ahT q
            (aL1 F (G k)
              (cvw F (G k) (hE k) (f k) (hemb k) (hf k) (Ioo T' T))) a b) K p -
        bUm r
          (C.ahT q
            (fun t x v w => C.aGK (F.w9 t) x v w) a b) K p‖ < ε := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    simpa only [bUm, dist_eq_norm, norm_sub_rev] using
      Metric.tendstoUniformlyOn_iff.mp (hscalar a b) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp mdf
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right j N).trans hk)⟩
end PoincareMT.aNa
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  (F : bY n M (Iio 0))
theorem wlC
    (m5 : ∀ t < 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0)
    (x : M) (v : Qb (𝓡 n) x) :
    (F.metric t).inner x v v ≤ (F.metric s).inner x v v := by
  have hm : AntitoneOn (fun t => (F.metric t).inner x v v) (Iio 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iio 0)
      (fun t ht => (F.equation t ht x v v).continuousWithinAt)
      (f' := fun t => -2 * (F.connection t).e4 x v v)
    · intro t ht
      exact (F.equation t (interior_subset ht) x v v).mono interior_subset
    · intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (m5 t (show t ∈ Iio (0 : ℝ) from interior_subset ht) x v)
  exact hm (hst.trans_lt ht) ht hst
theorem wlD
    (m5 : ∀ t < 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0) (f : M → ℝ) (x : M) :
    (F.metric s).cV x ((F.connection s).gradient f x) ≤
      (F.metric t).cV x ((F.connection t).gradient f x) := by
  apply ((F.connection s).cq9 f x (Real.sqrt_nonneg _)).mpr
  intro v
  apply ((F.connection t).b4x f x v).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (F.wlC m5 hst ht x v)
theorem wlE [T3Space M] [PreconnectedSpace M]
    (m5 : ∀ t < 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {α R : ℝ} (hα : 0 < α)
    (hcomplete : mC (F.metric (-α))) (hR : 1 ≤ R) :
    ∃ η : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ HasCompactSupport η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, ((F.metric (-α)).edist O x).toReal ≤ R → η x = 1) ∧
      (tsupport η ⊆ {x | ((F.metric (-α)).edist O x).toReal ≤ 5 * R}) ∧
      ∀ τ : ℝ, α ≤ τ → ∀ x : M,
        (F.metric (-τ)).cV x ((F.connection (-τ)).gradient η x) ≤
          bOC / R := by
  obtain ⟨η, hη, hc, hrange, hone, hsupp, oR⟩ :=
    (F.connection (-α)).hx7 hcomplete O hR
  refine ⟨η, hη, hc, hrange, hone, hsupp, fun τ hτ x => ?_⟩
  apply (F.wlD m5
    (neg_le_neg hτ) (neg_neg_of_pos hα) η x).trans
  exact (Real.sqrt_le_left (div_nonneg gpV.le
    (zero_lt_one.trans_le hR).le)).mpr (oR x)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma fQX (F : bY n M J) {t : ℝ}
    (ht : t ∈ J) {x : M}
    {X Y : (x : M) → Qb (𝓡 n) x}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qw (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ univ) (t, x) := by
  have hg := F.smooth (t, x) ⟨ht, mem_univ x⟩
  have hX' : Qw (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2))
      (J ×ˢ univ) (t, x) := (hX.comp (t, x) contMDiffAt_snd).contMDiffWithinAt
  have hY' : Qw (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Y p.2))
      (J ×ˢ univ) (t, x) := (hY.comp (t, x) contMDiffAt_snd).contMDiffWithinAt
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hX' hY'
  exact (contMDiffWithinAt_totalSpace.mp h).2
private lemma lGk
    {f : ℝ × M → ℝ} {t : ℝ} {x : M} (ht : t ∈ J)
    (hf : Qw (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ) (t, x))
    (oD : ∀ s, Qi (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f (s, y)) x)
    (v : Qb (𝓡 n) x) :
    Qp ℝ ∞ (fun s => mvfderiv (𝓡 n) (fun y => f (s, y)) x v) J t := by
  let e := extChartAt (𝓡 n) x
  have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hs : Qh 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hc : Qp ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => f (p.1, e.symm p.2))
      (J ×ˢ univ) (t, e x) := by
    have hp : Qh (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × Qa ℝ (Fin n) => (p.1, e.symm p.2)) (t, e x) :=
      contMDiffAt_fst.prodMk (hs.comp (t, e x) contMDiffAt_snd)
    have h := hf.comp_of_eq hp.contMDiffWithinAt
      (show MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, e.symm p.2))
        (J ×ˢ univ) (J ×ˢ univ) from fun p hp => ⟨hp.1, mem_univ _⟩) (by simp [hx])
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffWithinAt
  have hd := hc.fderivWithin (f := fun s z => f (s, e.symm z))
    (g := fun _ : ℝ => e x) contDiffWithinAt_const uniqueDiffOn_univ
    (m := ∞) (by simp) ht (by simp)
  simp only [fderivWithin_univ] at hd
  let w : Qa ℝ (Fin n) :=
    (mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x)).inverse v
  have hh := hd.clm_apply (contDiffWithinAt_const (c := w))
  apply hh.congr_of_eventuallyEq_insert
  apply Filter.Eventually.of_forall
  intro s
  have h := Poincare.Manifold.VectorField.g6e
    (p := x) (by simpa [e, hx] using oD s) (mem_extChartAt_target x) w
  have hi := Poincare.Manifold.VectorField.b4g
    (I := 𝓡 n) (p := x) (mem_extChartAt_target x)
  change fderiv ℝ ((fun y => f (s, y)) ∘ e.symm) (e x) w =
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f (s, y)) (e.symm (e x))
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x) w) at h
  dsimp only [w] at h
  rw [hi.self_apply_inverse, hx] at h
  exact h.symm
private lemma fTq
    {E G : Type*} [Qk E] [Ql ℝ E]
    [Qk G] [Ql ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {t : ℝ}
    (hf : ∀ v, Qp ℝ ∞ (fun s => f s v) J t) :
    Qp ℝ ∞ f J t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp_contDiffWithinAt t
    (contDiffWithinAt_pi.mpr fun i => hf _)
lemma dQ6 (F : bY n M J) {t : ℝ}
    (ht : t ∈ J) (x : M) (v w : Qb (𝓡 n) x) :
    Qp ℝ ∞ (fun s => (F.metric s).inner x v w) J t := by
  have h := F.fQX ht
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
  have h' := h.comp t (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
    (show MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ univ) from fun s hs => ⟨hs, mem_univ _⟩)
  simpa only [Function.comp_def, id_eq, FiberBundle.extend_apply_self] using h'.contDiffWithinAt
private lemma wkH
    (F : bY n M J) {t : ℝ} (ht : t ∈ J) {x : M}
    {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qp ℝ ∞ (fun s =>
      (F.metric s).inner x ((F.connection s).connection Y x (X x)) (Z x)) J t := by
  have oD (s : ℝ) (U V : (x : M) → Qb (𝓡 n) x)
      (hU : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% U) x)
      (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) x) :
      Qi (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (F.metric s).inner y (U y) (V y)) x := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    exact (hU.inner_bundle hV).mdifferentiableAt (by simp)
  have h := (((((lGk ht
    (F.fQX ht hY hZ) (fun s => oD s Y Z hY hZ) (X x)).add
    (lGk ht (F.fQX ht hZ hX)
      (fun s => oD s Z X hZ hX) (Y x))).sub
    (lGk ht (F.fQX ht hX hY)
      (fun s => oD s X Y hX hY) (Z x))).add
    (F.dQ6 ht x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x))).sub
    (F.dQ6 ht x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x))).add
    (F.dQ6 ht x (VectorField.mlieBracket (𝓡 n) Z X x) (Y x))
  apply (h.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq_insert
  exact Filter.Eventually.of_forall fun s => by
    have hk := (F.connection s).djU
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp))
    dsimp only [aO.aiR] at hk
    simp only [smul_eq_mul]
    linarith
private lemma wkI
    (F : bY n M J) {t : ℝ} (ht : t ∈ J) {x : M}
    {Y : (y : M) → Qb (𝓡 n) y}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (v : Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qp ℝ ∞ (fun s => (F.connection s).connection Y x v) J t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  have hg : Qp ℝ ∞ (fun s => (F.metric s).inner x) J t :=
    fTq fun u => fTq fun w =>
      F.dQ6 ht x u w
  have ays : Qp ℝ ∞ (fun s =>
      (F.metric s).inner x ((F.connection s).connection Y x v)) J t := by
    apply fTq
    intro w
    have h := wkH F ht
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v) hY
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
    simpa only [FiberBundle.extend_apply_self] using h
  have hi := ((F.metric t).akx x).contDiffAt_map_inverse.comp_contDiffWithinAt t hg
  have h := hi.clm_apply ays
  apply h.congr_of_eventuallyEq_insert
  exact Filter.Eventually.of_forall fun s =>
    (((F.metric s).akx x).inverse_apply_self _).symm
theorem o2S
    (F : bY n M J) {t : ℝ} (ht : t ∈ J) {x : M}
    {Y : (y : M) → Qb (𝓡 n) y}
    (hY : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qp ℝ ∞ (fun s => (F.connection s).connection Y x) J t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  exact fTq (wkI F ht hY)
lemma wkJ
    (F : bY n M J) {t : ℝ} (ht : t ∈ J)
    (f : M → ℝ) (x : M) (u v : Qb (𝓡 n) x) :
    Qp ℝ ∞ (fun s => (F.connection s).k8 f x u v) J t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have h := (F.o2S ht
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)).clm_apply
      (contDiffWithinAt_const (c := u))
  have h' := (mvfderiv (𝓡 n) f x).contDiff.contDiffAt.comp_contDiffWithinAt t h
  have h'' := (contDiffWithinAt_const (c :=
    mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y
      (FiberBundle.extend (Qa ℝ (Fin n)) v y)) x u)).sub h'
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self, Function.comp_def] at h'' ⊢
  convert h'' using 1
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma fMn
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).inner p.2
        ((F.connection p.1).connection Y p.2 (X p.2)) (Z p.2)) (t, x) := by
  have hXY := aO.cqZ hX hY
  have hYZ := aO.cqZ hY hZ
  have hZX := aO.cqZ hZ hX
  have h := (((((Poincare.Manifold.emB
    (F.cq7 ht hY hZ) hX).add
    (Poincare.Manifold.emB
      (F.cq7 ht hZ hX) hY)).sub
    (Poincare.Manifold.emB
      (F.cq7 ht hX hY) hZ)).add
    (F.cq7 ht hXY hZ)).sub
    (F.cq7 ht hYZ hX)).add
    (F.cq7 ht hZX hY)
  apply ((contMDiffAt_const (c := (1 / 2 : ℝ))).mul h).congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards
    [hsnd.eventually (aO.bHI hX),
      hsnd.eventually (aO.bHI hY),
      hsnd.eventually (aO.bHI hZ)]
    with p hpX hpY hpZ
  have hk := (F.connection p.1).djU hpX hpY hpZ
  dsimp only [aO.aiR] at hk
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  linarith
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
private theorem fMu (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U) {A : (x : M) → Qb (𝓡 n) x}
    {V : Fin k → (x : M) → Qb (𝓡 n) x}
    (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hV : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦ V i y)) x (A x) =
      D.j7 T x (Fin.cons (A x) (fun i ↦ V i x)) +
        ∑ i, T x (Function.update (fun j ↦ V j x) i (D.connection (V i) x (A x))) := by
  let AV : Fin (k + 1) → (y : M) → Qb (𝓡 n) y := Fin.cons A V
  have hAV (i : Fin (k + 1)) : Qd (𝓡 n)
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
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uUQ (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U) {A B : (x : M) → Qb (𝓡 n) x}
    {V : Fin k → (x : M) → Qb (𝓡 n) x}
    (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% B) U)
    (hV : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    D.j7 (D.j7 T) x
        (Fin.cons (A x) (Fin.cons (B x) (fun i ↦ V i x))) -
      D.j7 (D.j7 T) x
        (Fin.cons (B x) (Fin.cons (A x) (fun i ↦ V i x))) =
      -(∑ i, T x (Function.update (fun j ↦ V j x) i
        (D.abO A B (V i) x))) := by
  classical
  let Smooth (Z : (y : M) → Qb (𝓡 n) y) :=
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U
  let W : Fin 2 → (y : M) → Qb (𝓡 n) y := ![A, B]
  have hW (i : Fin 2) : Smooth (W i) := by
    fin_cases i
    · exact hA
    · exact hB
  let C (i : Fin 2) (Z : (y : M) → Qb (𝓡 n) y) :=
    fun y ↦ D.connection Z y (W i y)
  have hC (i : Fin 2) (a : Fin k) : Smooth (C i (V a)) := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g
    intro v
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hye : y ∈ U ∩ e.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    exact (b5J D (hU.inter e.open_baseSet)
      ((hW i).mono Set.inter_subset_left) ((hV a).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)).contMDiffAt
        ((hU.inter e.open_baseSet).mem_nhds hye)
  have c0z {l : ℕ} {P : (y : M) → Qb (𝓡 n) y}
      {S : Fin l → (y : M) → Qb (𝓡 n) y}
      (hP : Smooth P) (hS : ∀ i, Smooth (S i)) :
      ∀ i, Smooth ((Fin.cons P S : Fin (l + 1) →
        (y : M) → Qb (𝓡 n) y) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hP
    | succ i => exact hS i
  have oKm {l : ℕ} (P : (y : M) → Qb (𝓡 n) y)
      (S : Fin l → (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ (Fin.cons P S : Fin (l + 1) →
        (z : M) → Qb (𝓡 n) z) i y) = Fin.cons (P y) (fun i ↦ S i y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have ffL (S : Fin k → (y : M) → Qb (𝓡 n) y)
      (a : Fin k) (P : (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ Function.update S a P i y) =
        Function.update (fun i ↦ S i y) a (P y) := by
    funext i
    by_cases hi : i = a <;> simp [Function.update, hi]
  let Z (i : Fin 2) (a : Fin k) := Function.update V a (C i (V a))
  have hZ (i : Fin 2) (a b : Fin k) : Smooth (Z i a b) := by
    by_cases hb : b = a
    · subst b
      simpa only [Z, Function.update_self] using hC i a
    · simpa only [Z, Function.update_of_ne hb] using hV b
  let K := D.j7 T
  let K2 := D.j7 K
  have hK : vX K := aBA D hT
  let f := fun y ↦ T y (fun a ↦ V a y)
  let F (i : Fin 2) := fun y ↦ mvfderiv (𝓡 n) f y (W i y)
  have hF (i : Fin 2) : F i =ᶠ[𝓝 x]
      (fun y ↦ K y (Fin.cons (W i y) (fun a ↦ V a y)) +
        ∑ a, T y (fun b ↦ Z i a b y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [F, f, K, Z, ffL, C] using
      fMu D hT hU (hW i) hV hy
  have hKs (i : Fin 2) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ K y (Fin.cons (W i y) (fun a ↦ V a y))) U := by
    simpa only [oKm] using hK.2 U hU _ (c0z (hW i) hV)
  have hTs (i : Fin 2) (a : Fin k) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ T y (fun b ↦ Z i a b y)) U := hT.2 U hU _ (hZ i a)
  have hKd (i : Fin 2) := ((hKs i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hTd (i : Fin 2) (a : Fin k) :=
    ((hTs i a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hSd (i : Fin 2) : Qi (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ ∑ a, T y (fun b ↦ Z i a b y)) x := by
    simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ)
      (fun a _ ↦ hTd i a)
  have cti (i j : Fin 2) :
      mvfderiv (𝓡 n) (fun y ↦ ∑ a, T y (fun b ↦ Z j a b y)) x (W i x) =
        ∑ a, mvfderiv (𝓡 n) (fun y ↦ T y (fun b ↦ Z j a b y)) x (W i x) := by
    have hs (s : Finset (Fin k)) :
        mvfderiv (𝓡 n) (fun y ↦ ∑ a ∈ s, T y (fun b ↦ Z j a b y)) x (W i x) =
          ∑ a ∈ s, mvfderiv (𝓡 n) (fun y ↦ T y (fun b ↦ Z j a b y)) x (W i x) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
      | @insert a s ha ih =>
        have hss : Qi (𝓡 n) 𝓘(ℝ, ℝ)
            (fun y ↦ ∑ b ∈ s, T y (fun c ↦ Z j b c y)) x := by
          have hh : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
              (fun y ↦ ∑ b ∈ s, T y (fun c ↦ Z j b c y)) x :=
            ContMDiffAt.sum (fun b _ ↦ (hTs j b).contMDiffAt (hU.mem_nhds hx))
          exact hh.mdifferentiableAt (by simp)
        simp only [Finset.sum_insert ha]
        erw [mvfderiv_add (hTd j a) hss, add_apply, ih]
    exact hs Finset.univ
  have lhQ (i j : Fin 2) :
      mvfderiv (𝓡 n) (fun y ↦ K y (Fin.cons (W j y) (fun a ↦ V a y))) x (W i x) =
        K2 x (Fin.cons (W i x) (Fin.cons (W j x) (fun a ↦ V a x))) +
          K x (Fin.cons (C i (W j) x) (fun a ↦ V a x)) +
          ∑ a, K x (Fin.cons (W j x)
            (Function.update (fun b ↦ V b x) a (C i (V a) x))) := by
    have he := fMu D hK hU (hW i) (c0z (hW j) hV) hx
    simp only [oKm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update] at he
    change _ = K2 x _ + (K x _ + ∑ a, K x _) at he
    simpa only [add_assoc, C] using he
  let H (i j : Fin 2) (a b : Fin k) :=
    T x (Function.update (Function.update (fun l ↦ V l x) a (C j (V a) x)) b
      (C i (Z j a b) x))
  have lh7 (i j : Fin 2) (a : Fin k) :
      mvfderiv (𝓡 n) (fun y ↦ T y (fun b ↦ Z j a b y)) x (W i x) =
        K x (Fin.cons (W i x) (Function.update (fun b ↦ V b x) a (C j (V a) x))) +
          ∑ b, H i j a b := by
    simpa only [Z, ffL, H, K, C] using
      fMu D hT hU (hW i) (hZ j a) hx
  have aZC (i j : Fin 2) : mvfderiv (𝓡 n) (F j) x (W i x) =
      K2 x (Fin.cons (W i x) (Fin.cons (W j x) (fun a ↦ V a x))) +
        K x (Fin.cons (C i (W j) x) (fun a ↦ V a x)) +
        (∑ a, K x (Fin.cons (W j x) (Function.update (fun b ↦ V b x) a (C i (V a) x)))) +
        (∑ a, K x (Fin.cons (W i x) (Function.update (fun b ↦ V b x) a (C j (V a) x)))) +
        ∑ a, ∑ b, H i j a b := by
    have he : mvfderiv (𝓡 n) (F j) x = mvfderiv (𝓡 n)
        (fun y ↦ K y (Fin.cons (W j y) (fun a ↦ V a y)) +
          ∑ a, T y (fun b ↦ Z j a b y)) x := (hF j).mfderiv_eq
    rw [he]
    erw [mvfderiv_add (hKd j) (hSd j), add_apply]
    rw [lhQ, cti]
    simp only [lh7, Finset.sum_add_distrib]
    ring
  have lh8 : (∑ a, ∑ b, H 0 1 a b) - (∑ a, ∑ b, H 1 0 a b) =
      (∑ a, T x (Function.update (fun b ↦ V b x) a (C 0 (C 1 (V a)) x))) -
        ∑ a, T x (Function.update (fun b ↦ V b x) a (C 1 (C 0 (V a)) x)) := by
    have hterm (a b : Fin k) : H 0 1 a b - H 1 0 b a =
        if b = a then
          T x (Function.update (fun l ↦ V l x) a (C 0 (C 1 (V a)) x)) -
            T x (Function.update (fun l ↦ V l x) a (C 1 (C 0 (V a)) x))
        else 0 := by
      by_cases hb : b = a
      · subst b
        simp only [H, Z, Function.update_self, Function.update_idem, if_true]
      · simp only [H, Z, Function.update_of_ne hb, Function.update_of_ne (Ne.symm hb),
          if_neg hb]
        rw [Function.update_comm (Ne.symm hb), sub_self]
    calc
      _ = ∑ a, ∑ b, (H 0 1 a b - H 1 0 b a) := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun a b ↦ H 1 0 b a)]
      _ = _ := by simp [hterm, Finset.sum_sub_distrib]
  let br := VectorField.mlieBracket (𝓡 n) A B
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hbr : Smooth br := by
    intro y hy
    exact (((hA y hy).contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (m := ⊤) (n := ⊤) ((hB y hy).contMDiffAt (hU.mem_nhds hy))
      (by simp)).contMDiffWithinAt
  have e9y : C 0 (W 1) x - C 1 (W 0) x = br x :=
    c0x D
      (((hA x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hB x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hKB : K x (Fin.cons (br x) (fun a ↦ V a x)) =
      K x (Fin.cons (C 0 (W 1) x) (fun a ↦ V a x)) -
        K x (Fin.cons (C 1 (W 0) x) (fun a ↦ V a x)) := by
    obtain ⟨L, hL⟩ := hK.1 x
    rw [← e9y]
    simp only [hL]
    simpa only [Fin.update_cons_zero] using L.map_update_sub
      (Fin.cons (C 0 (W 1) x) (fun a ↦ V a x)) 0 (C 0 (W 1) x) (C 1 (W 0) x)
  have hcomm := ibD hU (hT.2 U hU V hV) hA hB hx
  have lh9 := fMu D hT hU hbr hV hx
  change mvfderiv (𝓡 n) f x (br x) =
    mvfderiv (𝓡 n) (F 1) x (W 0 x) - mvfderiv (𝓡 n) (F 0) x (W 1 x) at hcomm
  rw [aZC, aZC] at hcomm
  change mvfderiv (𝓡 n) f x (br x) = K x _ + _ at lh9
  rw [hKB] at lh9
  have hout :
      K2 x (Fin.cons (W 0 x) (Fin.cons (W 1 x) (fun a ↦ V a x))) -
        K2 x (Fin.cons (W 1 x) (Fin.cons (W 0 x) (fun a ↦ V a x))) =
      (∑ a, T x (Function.update (fun b ↦ V b x) a (D.connection (V a) x (br x)))) -
        ((∑ a, ∑ b, H 0 1 a b) - (∑ a, ∑ b, H 1 0 a b)) := by
    linarith only [hcomm, lh9]
  have hR (a : Fin k) : T x (Function.update (fun b ↦ V b x) a
        (D.abO A B (V a) x)) =
      T x (Function.update (fun b ↦ V b x) a (C 0 (C 1 (V a)) x)) -
        T x (Function.update (fun b ↦ V b x) a (C 1 (C 0 (V a)) x)) -
        T x (Function.update (fun b ↦ V b x) a (D.connection (V a) x (br x))) := by
    obtain ⟨L, hL⟩ := hT.1 x
    simp only [aO.abO, hL, L.map_update_sub]
    rfl
  rw [lh8] at hout
  change K2 x (Fin.cons (W 0 x) (Fin.cons (W 1 x) (fun a ↦ V a x))) -
      K2 x (Fin.cons (W 1 x) (Fin.cons (W 0 x) (fun a ↦ V a x))) = _
  rw [hout]
  simp only [hR, Finset.sum_sub_distrib]
  ring
theorem d40 (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (a b : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    D.aaC T 2 x (Fin.cons a (Fin.cons b v)) -
      D.aaC T 2 x (Fin.cons b (Fin.cons a v)) =
      -(∑ i, T x (Function.update v i (D.curvature x a b (v i)))) := by
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let A := FiberBundle.extend (Qa ℝ (Fin n)) a
  let B := FiberBundle.extend (Qa ℝ (Fin n)) b
  let V := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i)
  have hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) e.baseSet := avC a
  have hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% B) e.baseSet := avC b
  have hV (i : Fin k) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (V i)) e.baseSet :=
    avC (v i)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he := uUQ D hT e.open_baseSet hA hB hV hx
  have hR (i : Fin k) : D.abO A B (V i) x = D.curvature x a b (v i) := by
    simpa only [A, B, V, FiberBundle.extend_apply_self] using
      bOc D e.open_baseSet hA hB (hV i) hx
  simpa only [hR, A, B, V, FiberBundle.extend_apply_self,
    aO.aaC] using he
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem isSmoothCovariantTensor_riemannEvaluation (D : aO g) :
    vX D.wX := by
  constructor
  · intro x
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let E := fun v : Qb (𝓡 n) x ↦ FiberBundle.extend (Qa ℝ (Fin n)) v
    have hE (v : Qb (𝓡 n) x) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (E v)) t.baseSet := avC v
    have ha1 (u u' v w : Qb (𝓡 n) x) :
        D.curvature x (u + u') v w = D.curvature x u v w + D.curvature x u' v w := by
      have h := d29 D t.open_baseSet (hE u) (hE u') (hE v) (hE w) hx
      rw [bOc D t.open_baseSet
        ((hE u).add_section (hE u')) (hE v) (hE w) hx] at h
      simpa only [Pi.add_apply, E, FiberBundle.extend_apply_self,
        aO.curvature] using! h
    have hs1 (c : ℝ) (u v w : Qb (𝓡 n) x) :
        D.curvature x (c • u) v w = c • D.curvature x u v w := by
      have h := dMv D t.open_baseSet
        (f := fun _ ↦ c) contMDiffOn_const (hE u) (hE v) (hE w) hx
      rw [bOc D t.open_baseSet
        (contMDiffOn_const.smul_section (hE u)) (hE v) (hE w) hx] at h
      simpa only [Pi.smul_apply', E, FiberBundle.extend_apply_self,
        aO.curvature] using! h
    have ha3 (u v w w' : Qb (𝓡 n) x) :
        D.curvature x u v (w + w') = D.curvature x u v w + D.curvature x u v w' := by
      have h := g77 D t.open_baseSet (hE u) (hE v) (hE w) (hE w') hx
      rw [bOc D t.open_baseSet
        (hE u) (hE v) ((hE w).add_section (hE w')) hx] at h
      simpa only [Pi.add_apply, E, FiberBundle.extend_apply_self,
        aO.curvature] using! h
    have hs3 (c : ℝ) (u v w : Qb (𝓡 n) x) :
        D.curvature x u v (c • w) = c • D.curvature x u v w := by
      have h := glW D t.open_baseSet
        (f := fun _ ↦ c) contMDiffOn_const (hE u) (hE v) (hE w) hx
      rw [bOc D t.open_baseSet
        (hE u) (hE v) (contMDiffOn_const.smul_section (hE w)) hx] at h
      simpa only [Pi.smul_apply', E, FiberBundle.extend_apply_self,
        aO.curvature] using! h
    have ha2 (u v v' w : Qb (𝓡 n) x) :
        D.curvature x u (v + v') w = D.curvature x u v w + D.curvature x u v' w := by
      rw [gwv D x (v + v') u w, ha1,
        gwv D x v u w, gwv D x v' u w]
      simp only [neg_add_rev]
      abel
    have hs2 (c : ℝ) (u v w : Qb (𝓡 n) x) :
        D.curvature x u (c • v) w = c • D.curvature x u v w := by
      rw [gwv D x (c • v) u w, hs1, gwv D x v u w]
      simp only [smul_neg]
    refine ⟨MultilinearMap.mk' (R := ℝ) (D.wX x) ?_ ?_, fun _ ↦ rfl⟩
    · intro v i a b
      fin_cases i <;>
        simp [aO.wX, Function.update,
          aO.jW, ha1, ha2, ha3, map_add, add_apply]
    · intro v i c a
      fin_cases i <;>
        simp [aO.wX, Function.update,
          aO.jW, hs1, hs2, hs3, map_smul, smul_apply, smul_eq_mul]
  · intro U hU X hX
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h := (jy0 D hU (hX 0) (hX 1) (hX 3)).inner_bundle (hX 2)
    apply h.congr
    intro x hx
    change g.inner x (D.curvature x (X 0 x) (X 1 x) (X 3 x)) (X 2 x) =
      g.inner x (D.abO (X 0) (X 1) (X 3) x) (X 2 x)
    rw [bOc D hU (hX 0) (hX 1) (hX 3) hx]
end PoincareMT.aaH
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def ayx (c : Qg M E) (v : E) :
    (y : M) → Qb (𝓡 n) y :=
  VectorField.mpullback (𝓡 n) 𝓘(ℝ, E) c (fun _ => v)
noncomputable def bWS (c : Qg M E)
    (i : Fin n) (y : M) : ℝ := c y i
private theorem ib3 {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target) :
    c.MDifferentiable (𝓡 n) 𝓘(ℝ, E) :=
  ⟨hc.mdifferentiableOn (by simp), hi.mdifferentiableOn (by simp)⟩
set_option backward.isDefEq.respectTransparency false in
theorem eqM {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) :
    (mfderiv (𝓡 n) 𝓘(ℝ, E) c y).IsInvertible :=
  ⟨(ib3 hc hi).mfderiv hy, rfl⟩
set_option backward.isDefEq.respectTransparency false in
theorem cZC {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) (v : E) :
    mvfderiv (𝓡 n) c y (ayx c v y) = v :=
  (eqM hc hi hy).self_apply_inverse v
set_option backward.isDefEq.respectTransparency false in
theorem bvt {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (v : E) :
    ayx c v (c.symm z) = mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z v := by
  apply ((ib3 hc hi).mfderiv (c.map_target hz)).injective
  change mvfderiv (𝓡 n) c (c.symm z) (ayx c v (c.symm z)) =
    mvfderiv (𝓡 n) c (c.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z v)
  rw [cZC hc hi (c.map_target hz)]
  have he := congrArg (fun A : E →L[ℝ] E => A v)
    ((ib3 hc hi).comp_symm_deriv hz)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using! he.symm
set_option backward.isDefEq.respectTransparency false in
theorem caj {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target) (v : E) :
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (ayx c v)) c.source := by
  intro y hy
  let V : (x : E) → Qb 𝓘(ℝ, E) x := fun _ => v
  have hv : Qh 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% V) (c y) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hv.mpullback_vectorField_preimage (hc.contMDiffAt (c.open_source.mem_nhds hy))
    (eqM hc hi hy) (by simp)).contMDiffWithinAt
theorem fML {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source) (i : Fin n) :
    Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bWS c i) c.source :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).contDiff.contMDiff.comp_contMDiffOn hc)
set_option backward.isDefEq.respectTransparency false in
theorem ffS {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    {y : M} (hy : y ∈ c.source) (i : Fin n) (a : Qb (𝓡 n) y) :
    mvfderiv (𝓡 n) (bWS c i) y a =
      (mvfderiv (𝓡 n) c y a) i := by
  let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have hd := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  change mvfderiv (𝓡 n) (p ∘ c) y a = _
  rw [mvfderiv_comp_apply y p.differentiableAt.mdifferentiableAt hd a]
  simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
    congrArg (fun K : E →L[ℝ] ℝ => K (mvfderiv (𝓡 n) c y a))
      (p.fderiv (x := c y))
theorem oLj {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) (i : Fin n) (v : E) :
    mvfderiv (𝓡 n) (bWS c i) y (ayx c v y) = v i := by
  rw [ffS hc hy, cZC hc hi hy]
theorem gwI (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y : (x : M) → Qb (𝓡 n) x}
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U) :
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (fun y => D.connection Y y (X y))) U := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply cAo g (fun y => D.connection Y y (X y))
  intro v
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  exact (b5J D (hU.inter t.open_baseSet)
    (hX.mono inter_subset_left) (hY.mono inter_subset_left)
    ((avC v).mono inter_subset_right)).contMDiffAt
      ((hU.inter t.open_baseSet).mem_nhds hx')
set_option backward.isDefEq.respectTransparency false in
theorem oLk {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) (u v : E) :
    VectorField.mlieBracket (𝓡 n) (ayx c u) (ayx c v) y = 0 := by
  apply ((ib3 hc hi).mfderiv hy).injective
  change mvfderiv (𝓡 n) c y
    (VectorField.mlieBracket (𝓡 n) (ayx c u) (ayx c v) y) =
      mvfderiv (𝓡 n) c y 0
  rw [map_zero]
  ext i
  rw [← ffS hc hy]
  have hconst (w : E) :
      (fun x => mvfderiv (𝓡 n) (bWS c i) x (ayx c w x))
        =ᶠ[𝓝 y] (fun _ => w i) := by
    filter_upwards [c.open_source.mem_nhds hy] with x hx
    exact oLj hc hi hx i w
  have hbr := ibD c.open_source (fML hc i)
    (caj hc hi u) (caj hc hi v) hy
  have hu : mvfderiv (𝓡 n)
      (fun x => mvfderiv (𝓡 n) (bWS c i) x (ayx c u x)) y =
      mvfderiv (𝓡 n) (fun _ : M => u i) y := (hconst u).mfderiv_eq
  have hv : mvfderiv (𝓡 n)
      (fun x => mvfderiv (𝓡 n) (bWS c i) x (ayx c v x)) y =
      mvfderiv (𝓡 n) (fun _ : M => v i) y := (hconst v).mfderiv_eq
  rw [hu, hv, mvfderiv_const, mvfderiv_const] at hbr
  simpa only [ContinuousLinearMap.zero_apply, sub_zero, PiLp.zero_apply] using hbr
set_option backward.isDefEq.respectTransparency false in
theorem oLh [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) (i : Fin n) (u v : E) :
    D.k8 (bWS c i) y (ayx c u y) (ayx c v y) =
      -mvfderiv (𝓡 n) (bWS c i) y
        (D.connection (ayx c v) y (ayx c u y)) := by
  have he : (fun x => mvfderiv (𝓡 n) (bWS c i) x (ayx c v x))
      =ᶠ[𝓝 y] (fun _ => v i) := by
    filter_upwards [c.open_source.mem_nhds hy] with x hx
    exact oLj hc hi hx i v
  have hd : mvfderiv (𝓡 n)
      (fun x => mvfderiv (𝓡 n) (bWS c i) x (ayx c v x)) y =
      mvfderiv (𝓡 n) (fun _ : M => v i) y := he.mfderiv_eq
  rw [← jyV D c.open_source
    (fML hc i) (caj hc hi u)
    (caj hc hi v) hy]
  simp only [aO.axg, hd, mvfderiv_const,
    ContinuousLinearMap.zero_apply, zero_sub]
set_option backward.isDefEq.respectTransparency false in
theorem uXI [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {U : Set M} (hU : IsOpen U) (hUc : U ⊆ c.source)
    {Y : (x : M) → Qb (𝓡 n) x}
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U)
    {y : M} (hy : y ∈ U) (i : Fin n) (u : E) :
    (mvfderiv (𝓡 n) c y
      (D.connection Y y (ayx c u y))) i =
      mvfderiv (𝓡 n)
          (fun x => mvfderiv (𝓡 n) (bWS c i) x (Y x)) y
          (ayx c u y) -
        D.k8 (bWS c i) y (ayx c u y) (Y y) := by
  have he := jyV D hU
    ((fML hc i).mono hUc)
    ((caj hc hi u).mono hUc) hY hy
  rw [aO.axg, ffS hc (hUc hy)] at he
  linarith only [he]
noncomputable def axl (D : aO g)
    (c : Qg M E) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    (-D.k8 (bWS c i) (c.symm z)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z (EuclideanSpace.basisFun (Fin n) ℝ j))
      (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z (EuclideanSpace.basisFun (Fin n) ℝ k))) •
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).smulRight
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).smulRight
            (EuclideanSpace.basisFun (Fin n) ℝ i))
private theorem uXJ [T2Space M] (D : aO g)
    {U : Set M} (hU : IsOpen U) {q : M → ℝ}
    (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) {x : M} (hx : x ∈ U) :
    ∃ B : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ,
      ∀ a b, B a b = D.k8 q x a b := by
  obtain ⟨A, hA⟩ := jyU D hU hq hx
  let B := (MultilinearMap.ofSubsingletonₗ ℝ ℝ (Qb (𝓡 n) x) ℝ
    (0 : Fin 1)).symm.toLinearMap.comp A.curryLeft
  refine ⟨B, ?_⟩
  intro a b
  change A (Fin.cons a (fun _ : Fin 1 => b)) = D.k8 q x a b
  exact (hA (Fin.cons a (fun _ : Fin 1 => b))).symm
set_option backward.isDefEq.respectTransparency false in
theorem oLl [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    {z : E} (hz : z ∈ c.target) (i : Fin n) (u v : E) :
    (axl D c z u v) i =
      -D.k8 (bWS c i) (c.symm z)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z v) := by
  classical
  let S : E →L[ℝ] Qb (𝓡 n) (c.symm z) :=
    mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨B, hB⟩ := uXJ D c.open_source
    (fML hc i) (c.map_target hz)
  have hS (w : E) : S w = ∑ j, w j • S (e j) := by
    have he : (∑ j, w j • e j) = w := by
      simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr w
    calc
      S w = S (∑ j, w j • e j) := congrArg S he.symm
      _ = ∑ j, w j • S (e j) := by simp only [map_sum, map_smul]
  have hsum : B (S u) (S v) = ∑ j, ∑ k, u j * v k * B (S (e j)) (S (e k)) := by
    rw [hS u, hS v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  have jU : (axl D c z u v) i =
      ∑ j, ∑ k, u j * v k *
        (-D.k8 (bWS c i) (c.symm z) (S (e j)) (S (e k))) := by
    simp only [axl, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [S, e, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] <;> rfl
  rw [jU]
  simp_rw [← hB, mul_neg]
  simpa only [S, Finset.sum_neg_distrib] using! congrArg Neg.neg hsum.symm
set_option backward.isDefEq.respectTransparency false in
theorem eOm [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (u v : E) :
    axl D c z u v =
      mvfderiv (𝓡 n) c (c.symm z)
        (D.connection (ayx c v) (c.symm z)
          (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u)) := by
  ext i
  rw [oLl D hc hz,
    ← bvt hc hi hz u, ← bvt hc hi hz v,
    oLh D hc hi (c.map_target hz), neg_neg,
    ffS hc (c.map_target hz)]
set_option backward.isDefEq.respectTransparency false in
theorem ib4 {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (a : Qb (𝓡 n) (c.symm z)) :
    mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z
      (mvfderiv (𝓡 n) c (c.symm z) a) = a := by
  apply ((ib3 hc hi).mfderiv (c.map_target hz)).injective
  change mvfderiv (𝓡 n) c (c.symm z)
    (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z (mvfderiv (𝓡 n) c (c.symm z) a)) =
      mvfderiv (𝓡 n) c (c.symm z) a
  rw [← bvt hc hi hz, cZC hc hi (c.map_target hz)]
noncomputable def dBi (c : Qg M E)
    (Y : (x : M) → Qb (𝓡 n) x) (z : E) : E :=
  mvfderiv (𝓡 n) c (c.symm z) (Y (c.symm z))
set_option backward.isDefEq.respectTransparency false in
theorem li4 {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {Y : (x : M) → Qb (𝓡 n) x} {z : E} (hz : z ∈ c.target)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) (c.symm z)) :
    Qq ℝ ∞ (dBi c Y) z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  have hq := (fML hc i).contMDiffAt
    (c.open_source.mem_nhds (c.map_target hz))
  have hd := cON hq hY
  have hcomp := hd.comp z (hi.contMDiffAt (c.open_target.mem_nhds hz))
  apply hcomp.contDiffAt.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hz] with w hw
  exact (ffS hc (c.map_target hw) i (Y (c.symm w))).symm
set_option backward.isDefEq.respectTransparency false in
theorem oLm {c : Qg M E}
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) {q : M → ℝ}
    (hq : Qi (𝓡 n) 𝓘(ℝ, ℝ) q (c.symm z)) (u : E) :
    fderiv ℝ (q ∘ c.symm) z u =
      mvfderiv (𝓡 n) q (c.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u) := by
  have he := mfderiv_comp z hq
    ((hi.contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
    congrArg (fun A => A u) he
set_option backward.isDefEq.respectTransparency false in
theorem uXK {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {Y : (x : M) → Qb (𝓡 n) x} {z : E} (hz : z ∈ c.target)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) (c.symm z))
    (i : Fin n) (u : E) :
    (fderiv ℝ (dBi c Y) z u) i =
      mvfderiv (𝓡 n)
        (fun y => mvfderiv (𝓡 n) (bWS c i) y (Y y))
        (c.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u) := by
  let p : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  let q : M → ℝ := fun y => mvfderiv (𝓡 n) (bWS c i) y (Y y)
  have hd := (li4 hc hi hz hY).differentiableAt (by simp)
  have hp := (p.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have he : (p ∘ dBi c Y) =ᶠ[𝓝 z] (q ∘ c.symm) := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact (ffS hc (c.map_target hw) i (Y (c.symm w))).symm
  have hq := cON
    ((fML hc i).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hz))) hY
  calc
    _ = fderiv ℝ (p ∘ dBi c Y) z u :=
      (congrArg (fun A => A u) hp).symm
    _ = fderiv ℝ (q ∘ c.symm) z u :=
      congrArg (fun A : E →L[ℝ] ℝ => A u) (he.fderiv_eq (𝕜 := ℝ))
    _ = _ := oLm hi hz (hq.mdifferentiableAt (by simp)) u
set_option backward.isDefEq.respectTransparency false in
theorem oLn [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {U : Set M} (hU : IsOpen U) (hUc : U ⊆ c.source)
    {Y : (x : M) → Qb (𝓡 n) x}
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U)
    {z : E} (hz : z ∈ c.target) (hzU : c.symm z ∈ U) (u : E) :
    mvfderiv (𝓡 n) c (c.symm z)
      (D.connection Y (c.symm z) (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u)) =
      fderiv ℝ (dBi c Y) z u +
        axl D c z u (dBi c Y z) := by
  ext i
  rw [PiLp.add_apply, uXK hc hi hz
    (hY.contMDiffAt (hU.mem_nhds hzU)), oLl D hc hz]
  rw [dBi, ib4 hc hi hz,
    ← bvt hc hi hz u,
    uXI D hc hi hU hUc hY hzU]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem d5L [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target) :
    Qu ℝ ∞ (axl D c) c.target := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v z hz
  have hZ := gwI D c.open_source
    (caj hc hi u) (caj hc hi v)
  have hs := li4 hc hi hz
    (hZ.contMDiffAt (c.open_source.mem_nhds (c.map_target hz)))
  apply (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [c.open_target.mem_nhds hz] with w hw
  rw [eOm D hc hi hw, dBi,
    bvt hc hi hw u]
set_option backward.isDefEq.respectTransparency false in
theorem gwH [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (u v : E) :
    axl D c z u v = axl D c z v u := by
  have hX (w : E) := ((caj hc hi w).contMDiffAt
    (c.open_source.mem_nhds (c.map_target hz))).mdifferentiableAt (by simp)
  have he := c0x D (hX u) (hX v)
  rw [oLk hc hi (c.map_target hz)] at he
  rw [eOm D hc hi hz, eOm D hc hi hz,
    ← bvt hc hi hz u, ← bvt hc hi hz v,
    sub_eq_zero.mp he]
set_option backward.isDefEq.respectTransparency false in
noncomputable def aIf (g : RiemannianMetric n M)
    (c : Qg M E) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let S : E →L[ℝ] Qb (𝓡 n) (c.symm z) :=
    mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z
  (g.inner (c.symm z)).bilinearComp S S
set_option backward.isDefEq.respectTransparency false in
theorem fMA (g : RiemannianMetric n M)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target) :
    Qu ℝ ∞ (aIf g c) c.target := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v z hz
  have hs := (caj hc hi u).inner_bundle (caj hc hi v)
  have hp := (hs.contMDiffAt (c.open_source.mem_nhds (c.map_target hz))).comp z
    (hi.contMDiffAt (c.open_target.mem_nhds hz))
  apply (hp.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [c.open_target.mem_nhds hz] with w hw
  change g.inner (c.symm w) _ _ = g.inner (c.symm w) _ _
  rw [bvt hc hi hw u, bvt hc hi hw v]
  rfl
theorem uXL (g : RiemannianMetric n M)
    (c : Qg M E) (z u v : E) :
    aIf g c z u v = aIf g c z v u :=
  g.symm _ _ _
set_option backward.isDefEq.respectTransparency false in
theorem jt2 (g : RiemannianMetric n M)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) {u : E} (hu : u ≠ 0) :
    0 < aIf g c z u u := by
  apply g.pos
  intro he
  have he' : mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u = 0 := he
  have hv : mvfderiv (𝓡 n) c (c.symm z)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u) = u := by
    rw [← bvt hc hi hz, cZC hc hi (c.map_target hz)]
  rw [he', map_zero] at hv
  exact hu hv.symm
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oLo {F : Type*}
    [Qk F] [Ql ℝ F]
    {B : E → E →L[ℝ] E →L[ℝ] F} {z : E}
    (hB : DifferentiableAt ℝ B z) (u v w : E) :
    fderiv ℝ (fun a => B a u v) z w = (fderiv ℝ B z w) u v := by
  have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply
    (hasFDerivAt_const v z)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, add_zero, zero_add] using!
    congrArg (fun A : E →L[ℝ] F => A w) h.fderiv
set_option backward.isDefEq.respectTransparency false in
theorem oK5 [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (u v w : E) :
    (fderiv ℝ (aIf g c) z v) u w =
      aIf g c z (axl D c z v u) w +
        aIf g c z u (axl D c z v w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun y => g.inner y (ayx c u y) (ayx c w y)
  have hX (a : E) := (caj hc hi a).contMDiffAt
    (c.open_source.mem_nhds (c.map_target hz))
  have hq : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ q (c.symm z) :=
    (hX u).inner_bundle (hX w)
  have he : (fun a => aIf g c a u w) =ᶠ[𝓝 z] (q ∘ c.symm) := by
    filter_upwards [c.open_target.mem_nhds hz] with a ha
    change g.inner (c.symm a) _ _ = g.inner (c.symm a) _ _
    rw [bvt hc hi ha u, bvt hc hi ha w]
    rfl
  have hb := bFF D (ayx c v)
    ((hX u).mdifferentiableAt (by simp)) ((hX w).mdifferentiableAt (by simp))
  calc
    _ = fderiv ℝ (fun a => aIf g c a u w) z v :=
      (oLo
        (((fMA g hc hi).contDiffAt
          (c.open_target.mem_nhds hz)).differentiableAt (by simp)) u w v).symm
    _ = fderiv ℝ (q ∘ c.symm) z v :=
      congrArg (fun A : E →L[ℝ] ℝ => A v) (he.fderiv_eq (𝕜 := ℝ))
    _ = mvfderiv (𝓡 n) q (c.symm z) (ayx c v (c.symm z)) := by
      rw [oLm hi hz (hq.mdifferentiableAt (by simp)),
        bvt hc hi hz]
    _ = _ := by
      rw [hb]
      simp only [aIf, ContinuousLinearMap.bilinearComp_apply,
        eOm D hc hi hz,
        bvt hc hi hz]
      erw [ib4 hc hi hz,
        ib4 hc hi hz]
      rfl
set_option backward.isDefEq.respectTransparency false in
theorem oLp [T2Space M] (D : aO g)
    {c : Qg M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {z : E} (hz : z ∈ c.target) (u v w : E) :
    mvfderiv (𝓡 n) c (c.symm z)
      (D.curvature (c.symm z)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z u)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z v)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm z w)) =
      (fderiv ℝ (axl D c) z u) v w -
        (fderiv ℝ (axl D c) z v) u w +
        axl D c z u (axl D c z v w) -
        axl D c z v (axl D c z u w) := by
  let Z (a b : E) : (y : M) → Qb (𝓡 n) y :=
    fun y => D.connection (ayx c b) y (ayx c a y)
  have hZ (a b : E) := gwI D c.open_source
    (caj hc hi a) (caj hc hi b)
  have he (a b : E) : dBi c (Z a b) =ᶠ[𝓝 z]
      (fun d => axl D c d a b) := by
    filter_upwards [c.open_target.mem_nhds hz] with d hd
    dsimp only [dBi, Z]
    erw [eOm D hc hi hd,
      bvt hc hi hd a]
  have hΓ := ((d5L D hc hi).contDiffAt
    (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hconn (a b d : E) :
      mvfderiv (𝓡 n) c (c.symm z)
        (D.connection (Z b d) (c.symm z) (ayx c a (c.symm z))) =
        (fderiv ℝ (axl D c) z a) b d +
          axl D c z a (axl D c z b d) := by
    rw [bvt hc hi hz a,
      oLn D hc hi c.open_source (fun _ h => h)
        (hZ b d) hz (c.map_target hz), (he b d).fderiv_eq,
      oLo hΓ, (he b d).eq_of_nhds]
  rw [← bvt hc hi hz u, ← bvt hc hi hz v,
    ← bvt hc hi hz w,
    ← bOc D c.open_source
      (caj hc hi u) (caj hc hi v)
      (caj hc hi w) (c.map_target hz),
    aO.abO,
    oLk hc hi (c.map_target hz), map_zero, sub_zero, map_sub]
  change mvfderiv (𝓡 n) c (c.symm z)
    (D.connection (Z v w) (c.symm z) (ayx c u (c.symm z))) -
    mvfderiv (𝓡 n) c (c.symm z)
      (D.connection (Z u w) (c.symm z) (ayx c v (c.symm z))) = _
  rw [hconn, hconn]
  abel
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem laplacian_nonpos_of_isLocalMax (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hmax : IsLocalMax f x) :
    D.laplacian f x ≤ 0 := by
  have hneg : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => -f y) x := by
    simpa only [Pi.neg_apply] using hf.neg
  have hmin : IsLocalMin (fun y => -f y) x := hmax.neg
  have hnonneg := D.eIN hneg hmin
  have ab7 : D.laplacian (fun y => -f y) x = -D.laplacian f x := by
    have hh (u v : Qb (𝓡 n) x) :
        D.k8 (fun y => -f y) x u v = -D.k8 f x u v := by
      unfold aO.k8 aO.axg
      simp only [mvfderiv_fun_neg, neg_apply, neg_sub]
      ring
    simp only [aO.laplacian, hh, Finset.sum_neg_distrib]
  rw [ab7] at hnonneg
  linarith
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M}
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
  have he : Qw (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
        ((F.metric q.1).inner q.2 (X q.2) (Y q.2))) (J ×ˢ U) p :=
    hm.clm_bundle_apply₂ (hX' p hp) (hY' p hp)
  simp only [Bundle.contMDiffWithinAt_totalSpace] at he
  exact he.2
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uTV (F : bY n M J)
    {q : M → ℝ} {X Y : (y : M) → Qb (𝓡 n) y}
    (hU : IsOpen U) (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qj
      (fun p : ℝ × M ↦ (F.connection p.1).axg q X Y p.2) (J ×ˢ U) := by
  have hqP : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ q p.2) (J ×ˢ U) :=
    hq.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have fO := (cf2 hU
    (cf2 hU hqP hY) hX).continuousOn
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
  let D : ℝ × M → E →L[ℝ] ℝ := fun p ↦
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q p.2).comp (S p.2)
  have hB : Qj B (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact (fMq F (hS v) (hS w)).continuousOn
  have hP : Qj P (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact (fMo F hO
      (hX.mono inter_subset_left) (hY.mono inter_subset_left) (hS v)).continuousOn
  have hD : Qj D (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact (cf2 hO
      ((hq.mono inter_subset_left).comp contMDiffOn_snd (fun _ hp ↦ hp.2))
      (hS v)).continuousOn
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  have hA : Qj A (J ×ˢ O) := continuousOn_const.clm_comp hB
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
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
  have ibB : Qq ℝ ∞ ContinuousLinearMap.inverse (A p0) :=
    (hInv hxT).contDiffAt_map_inverse
  have hAi : Qo (fun p ↦ (A p).inverse) (J ×ˢ O) p0 :=
    ibB.continuousAt.comp_continuousWithinAt (hA p0 hpO)
  have hrec : Qo (fun p ↦ (A p).inverse (Q (P p))) (J ×ˢ O) p0 :=
    hAi.clm_apply (Q.continuous.continuousAt.comp_continuousWithinAt (hP p0 hpO))
  have kJ : Qo (fun p : ℝ × M ↦ mvfderiv (𝓡 n) q p.2 (Z p))
      (J ×ˢ O) p0 := by
    apply ((hD p0 hpO).clm_apply hrec).congr_of_mem ?_ hpO
    intro p hp
    have he : (A p).inverse (Q (P p)) = t.continuousLinearMapAt ℝ p.2 (Z p) := by
      apply (hInv hp.2.2).inverse_apply_eq.mpr
      change Q (P p) = Q (B p (t.continuousLinearMapAt ℝ p.2 (Z p)))
      apply congrArg Q
      ext v
      change (F.metric p.1).inner p.2 (Z p) (S p.2 v) =
        (F.metric p.1).inner p.2 (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p))) (S p.2 v)
      rw [t.symmL_continuousLinearMapAt hp.2.2]
    change mvfderiv (𝓡 n) q p.2 (Z p) = D p ((A p).inverse (Q (P p)))
    rw [he]
    change mvfderiv (𝓡 n) q p.2 (Z p) =
      mvfderiv (𝓡 n) q p.2 (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p)))
    rw [t.symmL_continuousLinearMapAt hp.2.2]
  have hH : Qo
      (fun p : ℝ × M ↦ (F.connection p.1).axg q X Y p.2) (J ×ˢ O) p0 :=
    ((fO p0 hp0).mono (prod_mono Subset.rfl inter_subset_left)).sub kJ
  apply hH.mono_of_mem_nhdsWithin
  have hn : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hpt
  exact ⟨hp.1, hp.2, hpt⟩
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lhR (F : bY n M J) (hU : IsOpen U)
    (T : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ)
    (hT : ∀ (V : Set M), IsOpen V → V ⊆ U →
      ∀ (X Y : (y : M) → Qb (𝓡 n) y),
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) V →
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) V →
        Qj (fun p : ℝ × M ↦ T p ![X p.2, Y p.2]) (J ×ˢ V)) :
    Qj (fun p : ℝ × M ↦ ∑ i, T p
      ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i])
      (J ×ˢ U) := by
  classical
  let R := fun (p : ℝ × M) (a b : Qb (𝓡 n) p.2) ↦ T p ![a, b]
  have hu0 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 0 z = ![z, b] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu1 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 1 z = ![a, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have ha1 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      R p (a + b) z = R p a z + R p b z := by
    simpa only [R, hu0] using (T p).map_update_add ![a, z] 0 a b
  have ha2 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      R p z (a + b) = R p z a + R p z b := by
    simpa only [R, hu1] using (T p).map_update_add ![z, a] 1 a b
  have hs1 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      R p (c • a) b = c • R p a b := by
    simpa only [R, hu0] using (T p).map_update_smul ![a, b] 0 c a
  have hs2 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      R p a (c • b) = c • R p a b := by
    simpa only [R, hu1] using (T p).map_update_smul ![a, b] 1 c b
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
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  let C : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ R p (S p.2 v) (S p.2 w)
            map_add' := by intro a b; rw [map_add, ha2]
            map_smul' := by intro c a; rw [map_smul, hs2]; rfl }
        map_add' := by
          intro a b
          ext w
          change R p (S p.2 (a + b)) (S p.2 w) = _
          rw [map_add, ha1]
          rfl
        map_smul' := by
          intro c a
          ext w
          change R p (S p.2 (c • a)) (S p.2 w) = _
          rw [map_smul, hs1]
          rfl }
  have hB : Qj B (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact (fMq F (hS v) (hS w)).continuousOn
  have hC : Qj C (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact hT O hO inter_subset_left (fun y ↦ S y v) (fun y ↦ S y w) (hS v) (hS w)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  let H : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (C p)
  have hA : Qj A (J ×ˢ O) := continuousOn_const.clm_comp hB
  have hH : Qj H (J ×ˢ O) := continuousOn_const.clm_comp hC
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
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
  let L := fun p ↦ (A p).inverse.comp (H p)
  have ibB : Qq ℝ ∞ ContinuousLinearMap.inverse (A p0) :=
    (hInv hxT).contDiffAt_map_inverse
  have hL : Qo L (J ×ˢ O) p0 :=
    (ibB.continuousAt.comp_continuousWithinAt (hA p0 hpO)).clm_comp (hH p0 hpO)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let tr := fun p ↦ ∑ i, b.repr (L p (b i)) i
  have htr : Qo tr (J ×ˢ O) p0 := by
    rw [ContinuousWithinAt]
    apply tendsto_finsetSum
    intro i _
    exact (b.coord i).toContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt
      (hL.clm_apply continuousWithinAt_const)
  have er8 (p : ℝ × M) : LinearMap.trace ℝ E (L p).toLinearMap = tr p := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, tr]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have heq {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : tr p = ∑ i, T p
      ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i] := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric p.1).toRiemannianMetric⟩
    let e := (t.continuousLinearEquivAt ℝ p.2 hp).symm
    let K := e.toLinearEquiv.conj (L p).toLinearMap
    have hrec (v : E) : B p (L p v) = C p v := by
      apply Q.injective
      change A p ((A p).inverse (H p v)) = H p v
      exact (hInv hp).self_apply_inverse _
    have hK (a b : Qb (𝓡 n) p.2) : (F.metric p.1).inner p.2 (K a) b = R p a b := by
      have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e.symm b)) (hrec (e.symm a))
      have hSe (v : E) : S p.2 v = e v :=
        (congrFun (t.symm_continuousLinearEquivAt_eq hp) v).symm
      change (F.metric p.1).inner p.2 (S p.2 (L p (e.symm a))) (S p.2 (e.symm b)) =
        R p (S p.2 (e.symm a)) (S p.2 (e.symm b)) at h
      simp only [hSe, e.apply_symm_apply] at h
      exact h
    calc
      tr p = LinearMap.trace ℝ E (L p).toLinearMap := (er8 p).symm
      _ = LinearMap.trace ℝ (Qb (𝓡 n) p.2) K :=
        (LinearMap.trace_conj' (L p).toLinearMap e.toLinearEquiv).symm
      _ = ∑ i, inner ℝ ((F.metric p.1).orthonormalBasis p.2 i)
          (K ((F.metric p.1).orthonormalBasis p.2 i)) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ ((F.metric p.1).orthonormalBasis p.2).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change (F.metric p.1).inner p.2 ((F.metric p.1).orthonormalBasis p.2 i)
          (K ((F.metric p.1).orthonormalBasis p.2 i)) =
            R p ((F.metric p.1).orthonormalBasis p.2 i) ((F.metric p.1).orthonormalBasis p.2 i)
        rw [(F.metric p.1).symm, hK]
  have htrace : Qo (fun p : ℝ × M ↦ ∑ i, T p
      ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i])
      (J ×ˢ O) p0 := by
    apply htr.congr_of_mem ?_ hpO
    intro p hp
    exact (heq hp.2.2).symm
  apply htrace.mono_of_mem_nhdsWithin
  have hn : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hpt
  exact ⟨hp.1, hp.2, hpt⟩
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem lhS [T2Space M] (F : bY n M J)
    {q : M → ℝ} (hU : IsOpen U) (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) :
    Qj (fun p : ℝ × M ↦ (F.connection p.1).laplacian q p.2) (J ×ˢ U) := by
  classical
  let T : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ :=
    fun p ↦ if hp : p.2 ∈ U then
      Classical.choose (jyU (F.connection p.1) hU hq hp)
      else 0
  have hT (p : ℝ × M) (hp : p.2 ∈ U) (v : Fin 2 → Qb (𝓡 n) p.2) :
      (F.connection p.1).k8 q p.2 (v 0) (v 1) = T p v := by
    simp only [T, dif_pos hp]
    exact Classical.choose_spec
      (jyU (F.connection p.1) hU hq hp) v
  have htrace := lhR F hU T (by
    intro V hV hVU X Y hX hY
    apply (uTV F hV (hq.mono hVU) hX hY).congr
    intro p hp
    change T p ![X p.2, Y p.2] =
      (F.connection p.1).axg q X Y p.2
    calc
      T p ![X p.2, Y p.2] = (F.connection p.1).k8 q p.2 (X p.2) (Y p.2) :=
        (hT p (hVU hp.2) ![X p.2, Y p.2]).symm
      _ = (F.connection p.1).axg q X Y p.2 :=
        (jyV (F.connection p.1)
          hV (hq.mono hVU) hX hY hp.2).symm)
  apply htrace.congr
  intro p hp
  apply Finset.sum_congr rfl
  intro i _
  exact hT p hp.2 ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem uTW (F : bY n M J)
    {q : M → ℝ} (hU : IsOpen U) (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) :
    Qj (fun p : ℝ × M ↦ aOX (F.metric p.1) q p.2) (J ×ˢ U) := by
  classical
  let T : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ :=
    fun p ↦ MultilinearMap.mk' (R := ℝ)
      (fun v ↦ mvfderiv (𝓡 n) q p.2 (v 0) * mvfderiv (𝓡 n) q p.2 (v 1))
      (by
        intro v i a b
        fin_cases i <;> simp [Function.update, map_add, add_mul, mul_add])
      (by
        intro v i c a
        fin_cases i <;> simp [Function.update, map_smul, smul_eq_mul, mul_assoc, mul_left_comm])
  have htrace := lhR F hU T (by
    intro V hV hVU X Y hX hY
    exact ((ffJ hV (hq.mono hVU) hX).mul
      (ffJ hV (hq.mono hVU) hY)).continuousOn.comp
        continuousOn_snd (fun _ hp ↦ hp.2))
  simpa only [aOX, T, MultilinearMap.mk'_apply, pow_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using htrace
theorem gwr (F : bY n M J) (hU : IsOpen U)
    (T : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ)
    (hT : ∀ (V : Set M), IsOpen V → V ⊆ U →
      ∀ (X Y : (y : M) → Qb (𝓡 n) y),
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) V →
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) V →
        Qj (fun p : ℝ × M ↦ T p ![X p.2, Y p.2]) (J ×ˢ V)) :
    Qj (fun p : ℝ × M ↦ ∑ i, T p
      ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i])
      (J ×ˢ U) :=
  lhR F hU T hT
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem er5
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        (F.connection p.1).e4 p.2 (X p.2) (Y p.2)) (t, x) := by
  have d7 := F.cq7 ht hX hY
  have hderiv := Poincare.Manifold.cNZ d7
  have heq :
      (fun p : ℝ × M => deriv (fun s =>
        (F.metric s).inner p.2 (X p.2) (Y p.2)) p.1) =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × M => -2 *
        (F.connection p.1).e4 p.2 (X p.2) (Y p.2)) := by
    have htime : ∀ᶠ s in 𝓝 t, s ∈ interior J :=
      isOpen_interior.mem_nhds ht
    have hprod : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.1 ∈ interior J := by
      filter_upwards [(continuousAt_fst : Jc Prod.fst (t, x)).eventually htime]
        with p hp
      exact hp
    filter_upwards [hprod] with p hp
    exact (F.equation p.1 (interior_subset hp) p.2 (X p.2) (Y p.2)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hp) |>.deriv
  have heq' :
      (fun p : ℝ × M => deriv (fun s =>
        (F.metric (s, p.2).1).inner (s, p.2).2 (X (s, p.2).2) (Y (s, p.2).2)) p.1) =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × M => -2 *
        (F.connection p.1).e4 p.2 (X p.2) (Y p.2)) := by
    simpa only [Prod.fst, Prod.snd] using heq
  have hderiv' := hderiv.congr_of_eventuallyEq heq'.symm
  have jg := hderiv'.div_const (-2 : ℝ)
  convert jg using 1 <;> ext p <;> ring
theorem uRB
    (hC : ai0.{u})
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (v : Qb (𝓡 n) x) :
    Qr (fun s => mvfderiv (𝓡 n)
      (fun y => (F.connection s).e4 y (X y) (Y y)) x v)
      (mvfderiv (𝓡 n) (fun y =>
        (F.connection t).agS (F.connection t).v9 y
            ![X y, Y y] + (F.connection t).bhf y (X y) (Y y)) x v) t := by
  apply Poincare.Manifold.c64
    (er5 F ht hX hY)
  · intro y
    exact (hC.e4_evolution n M J F t (interior_subset ht) y (X y) (Y y)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
end PoincareMT.bY
end
section
universe u
namespace PoincareMT
def cIf
    (F : uO.{u}) (epsilon C Q s : ℝ) : Prop :=
  ∀ y : (F.slice s).carrier, Q ≤ F.scalar ⟨s, y⟩ →
    Nonempty (aRg (F := F) s y epsilon C)
def c0I
    (F : uO.{u})
    (epsilon C t : ℝ) (x : (F.slice t).carrier) : Prop :=
  ∀ s, s ∈ F.interval → s ≤ t → ∀ a, a < s →
    ∃ u, u ∈ F.interval ∧ a < u ∧ u ≤ s ∧
      cIf F epsilon C
        (4 * F.scalar ⟨t, x⟩) u
theorem esK.oOR
    {F : uO.{u}} {epsilon C t : ℝ}
    {x : (F.slice t).carrier}
    (h : esK F epsilon C t x) :
    c0I F epsilon C t x := by
  intro s hs hst a has
  exact ⟨s, hs, has, le_rfl, h s hs hst⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
section Ordinary
variable {n : ℕ} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
abbrev a82 (g : ℝ → RiemannianMetric n C) :=
  (t : ℝ) → aO (g t)
def eOK (g : ℝ → RiemannianMetric n C)
    (D : a82 g) (I : mO) : Prop :=
  ∀ t ∈ I.domain, ∀ x : C, ∀ u v : Qb (𝓡 n) x,
    Qv (fun s ↦ (g s).inner x u v)
      (-2 * (D t).e4 x u v) I.domain t
noncomputable def esM (g : RiemannianMetric n C)
    (D : aO g) (V : (x : C) → Qb (𝓡 n) x)
    (x : C) (u v : Qb (𝓡 n) x) : ℝ :=
  g.inner x (D.connection V x u) v + g.inner x u (D.connection V x v)
end Ordinary
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
def esN (D : arj F S)
    (U : Set F.Point) : Prop :=
  ∀ p ∈ U, ∀ u v : F.Horizontal p,
    byf F p u v = -2 * arB D p u v
variable {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
def jAu {e : aFv F T C}
    (G : aX3 e) (D : a82 G.metric) : Prop :=
  ∀ t (ht : t ∈ K.domain), ∀ x : C, ∀ u v : Qb (𝓡 n) x,
    Qv (fun s ↦ (G.metric s).inner x u v)
      (-2 * (D t).e4 x u v - esM (G.metric t) (D t)
        (aRh G ⟨t, ht⟩) x u v) K.domain t
structure aZN (D : arj F S)
    (e : auf F T C) (G : aPa e) where
  flow : bY n C K.domain
  ahN : flow.metric = G.metric
  amg : ∀ t : T.Point, ∀ x u v,
    (flow.metric t.val).inner x u v =
      F.q8.inner (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v)
  lkv : ∀ t : T.Point, ∀ x u v,
    (flow.connection t.val).e4 x u v =
      arB D (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT
noncomputable section
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
def ctw (x : M) : TopologicalSpace.Opens (Qa ℝ (Fin n)) :=
  ⟨(chartAt (Qa ℝ (Fin n)) x).target,
    (chartAt (Qa ℝ (Fin n)) x).open_target⟩
def u4G
    (x : M) :
    Jb (𝓡 n) (𝓡 n) (ctw (n := n) x) M ∞ := by
  classical
  let pe : PartialEquiv (ctw (n := n) x) M :=
    { toFun := fun z : ctw x ↦
        (chartAt (Qa ℝ (Fin n)) x).symm z
      invFun := fun y : M ↦
        if hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source then
          ⟨(chartAt (Qa ℝ (Fin n)) x) y,
              by simpa [ctw] using
                (chartAt (Qa ℝ (Fin n)) x).map_source hy⟩
        else
          ⟨(chartAt (Qa ℝ (Fin n)) x) x,
            by simpa [ctw] using
              (chartAt (Qa ℝ (Fin n)) x).map_source
                (mem_chart_source (Qa ℝ (Fin n)) x)⟩
      source := Set.univ
      target := (chartAt (Qa ℝ (Fin n)) x).source
      map_source' := by
        intro z hz
        exact (chartAt (Qa ℝ (Fin n)) x).symm.map_source z.property
      map_target' := by
        intro y hy
        exact Set.mem_univ _
      left_inv' := by
        intro z hz
        apply Subtype.ext
        split
        · rename_i hy
          change (chartAt (Qa ℝ (Fin n)) x)
              ((chartAt (Qa ℝ (Fin n)) x).symm (z : Qa ℝ (Fin n))) = z
          exact (chartAt (Qa ℝ (Fin n)) x).right_inv z.property
        · rename_i hy
          exact False.elim (hy ((chartAt (Qa ℝ (Fin n)) x).symm.map_source z.property))
      right_inv' := by
        intro y hy
        simp only [dif_pos hy]
        exact (chartAt (Qa ℝ (Fin n)) x).left_inv hy
      }
  let result : Jb (𝓡 n) (𝓡 n)
      (ctw (n := n) x) M ∞ :=
    { toPartialEquiv := pe
      open_source := isOpen_univ
      open_target := (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source
      contMDiffOn_toFun := by
        intro z hz
        change Qw (𝓡 n) (𝓡 n) ∞
          (fun w : ctw (n := n) x ↦
            (chartAt (Qa ℝ (Fin n)) x).symm w)
          Set.univ z
        rw [contMDiffWithinAt_univ, contMDiffAt_subtype_iff]
        exact (contMDiffOn_chart_symm (x := x)).contMDiffAt
          ((chartAt (Qa ℝ (Fin n)) x).open_target.mem_nhds z.property)
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n)
          (ctw (n := n) x) pe.invFun pe.target y).mp
        apply ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := x)).contMDiffAt
          ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)
          |>.contMDiffWithinAt).congr
        · intro z hz
          simpa [pe, Function.comp_def, ctw, dif_pos hz]
        · simpa [pe, Function.comp_def, ctw, dif_pos hy] }
  exact result
def jAB {I : mO}
    (D : ayA I) {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] (x : M) :
    D.Point × ctw (n := n) x → D.Point × M :=
  fun p => (p.1, (chartAt (Qa ℝ (Fin n)) x).symm p.2)
def u4H {I : mO}
    (D : ayA I) {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] (x : M) :
    Jb (gI n) (gI n)
      (D.Point × ctw (n := n) x) (D.Point × M) ∞ := by
  let e₁ : Jb (𝓡∂ 1) (𝓡∂ 1) D.Point D.Point ∞ :=
    (Diffeomorph.refl (𝓡∂ 1) D.Point ∞).toPartialDiffeomorph
  let e₂ := u4G (n := n) x
  let result : Jb (gI n) (gI n)
      (D.Point × ctw (n := n) x) (D.Point × M) ∞ :=
    { toPartialEquiv := e₁.toPartialEquiv.prod e₂.toPartialEquiv
      open_source := by
        change IsOpen ((Set.univ : Set D.Point) ×ˢ
          (Set.univ : Set (ctw (n := n) x)))
        exact (isOpen_univ : IsOpen (Set.univ : Set D.Point)).prod
          (isOpen_univ : IsOpen (Set.univ : Set (ctw (n := n) x)))
      open_target := by
        change IsOpen ((Set.univ : Set D.Point) ×ˢ
          (chartAt (Qa ℝ (Fin n)) x).source)
        exact (isOpen_univ : IsOpen (Set.univ : Set D.Point)).prod
          (chartAt (Qa ℝ (Fin n)) x).open_source
      contMDiffOn_toFun := by
        change Qd (gI n) (gI n) ∞
          (Prod.map (e₁ : D.Point → D.Point)
            (e₂ : ctw (n := n) x → M))
          (e₁.source ×ˢ e₂.source)
        exact e₁.contMDiffOn_toFun.prodMap e₂.contMDiffOn_toFun
      contMDiffOn_invFun := by
        change Qd (gI n) (gI n) ∞
          (Prod.map (e₁.invFun : D.Point → D.Point)
            (e₂.invFun : M → ctw (n := n) x))
          (e₁.target ×ˢ e₂.target)
        exact e₁.contMDiffOn_invFun.prodMap e₂.contMDiffOn_invFun }
  exact result
theorem oNQ {I : mO}
    (D : ayA I) (x : M) :
    IsLocalDiffeomorph (gI n) (gI n) ∞
      (jAB (n := n) D x) := by
  intro p
  refine ⟨u4H (n := n) D x, ?_, ?_⟩
  · exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · intro q hq
    rfl
theorem u4I {I : mO}
    (D : ayA I) (x : M) :
    Function.Injective (jAB (n := n) D x) := by
  intro p q hpq
  apply Prod.ext
  · exact congrArg (fun z : D.Point × M => z.1) hpq
  apply Subtype.ext
  exact (chartAt (Qa ℝ (Fin n)) x).symm.injOn
    p.2.property q.2.property (congrArg Prod.snd hpq)
def aYX.lkD
    {g : ℝ → RiemannianMetric n M} {I : mO}
    (P : aYX g I) (x : M) :
    auf P.e9 (P.oZ.interval I)
      (ctw (n := n) x) := by
  let D := P.oZ.interval I
  let f := jAB (n := n) D x
  have hf := oNQ (n := n) D x
  have hlocal : IsLocalDiffeomorph (gI n) (gI n) ∞
      (P.aLW ∘ f) := by
    intro p
    exact (hf p).comp _ _ (P.aLW.isLocalDiffeomorph (f p))
  refine
    { adn := Set.Subset.refl _
      tol9 := P.aLW ∘ f
      embedding := ?_
      asE := ?_
      bAu := ?_
      bqJ := ?_
      smooth := hlocal.contMDiff
      b09 := fun p =>
        ((hlocal p).mfderivToContinuousLinearEquiv (by simp)).injective }
  · exact P.aLW.toHomeomorph.isEmbedding.comp
      (hf.isLocalHomeomorph.isOpenEmbedding_of_injective
        (u4I (n := n) D x)).isEmbedding
  · intro p
    change (P.aLW (f p)).1.val = p.1.val
    rw [P.c0K]
    rfl
  · intro y
    exact hlocal.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  · intro t y
    have heq : (P.aLW : D.Point × M → P.e9.Point) =
        P.amx.tol9 := by
      funext p
      exact (P.c0K p).trans (P.bIM p).symm
    dsimp only [Function.comp_def, f, jAB]
    rw [heq]
    exact P.amx.bqJ t
      ((chartAt (Qa ℝ (Fin n)) x).symm y)
theorem aYX.u4J
    {g : ℝ → RiemannianMetric n M} {I : mO}
    (P : aYX g I) (x : M) :
    IsLocalDiffeomorph (gI n) (gI n) ∞
      (P.lkD x).tol9 := by
  intro p
  exact (oNQ (n := n) _ x p).comp _ _
    (P.aLW.isLocalDiffeomorph _)
def aYX.jN
    {g : ℝ → RiemannianMetric n M} {I : mO}
    (P : aYX g I) :
    b08 P.e9 P.oZ where
  index := M
  interval _ := I
  wA := ctw
  cylinder := P.lkD
  metric x := (P.fNs.d7P _ I (P.lkD x)).some
  aHq := P.u4J
  covers p := by
    let x := p.2
    let y : ctw (n := n) x :=
      ⟨(chartAt (Qa ℝ (Fin n)) x) x,
        (chartAt (Qa ℝ (Fin n)) x).map_source
          (mem_chart_source (Qa ℝ (Fin n)) x)⟩
    refine ⟨x, (p.1, y), ?_⟩
    change P.aLW (p.1,
      (chartAt (Qa ℝ (Fin n)) x).symm y) = p
    rw [P.c0K]
    apply Prod.ext
    · rfl
    exact (chartAt (Qa ℝ (Fin n)) x).left_inv
      (mem_chart_source (Qa ℝ (Fin n)) x)
end
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter
universe u v
namespace PoincareMT.aFv
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
theorem oN3 (e : aFv F T C)
    {V : (p : T.Point × C) → Qb (𝓡 n) p.2} {p : T.Point × C}
    (hV : Qh (gI n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n)) q.2 (V q)) p) :
    Qh (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal)
        (e.tol9 q) (e.da3 q.1 q.2 (V q))) p := by
  have he : Qn ((gI n).prod (𝓡 n)) (gI n) ∞
      (fun z : (T.Point × C) × C => e.tol9 (z.1.1, z.2)) :=
    e.smooth.comp (contMDiff_fst.fst.prodMk contMDiff_snd)
  have hd : Qh (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun q => TotalSpace.mk' (ahC n)
        (E := (Qb (gI n) : F.Point → Type _)) (e.tol9 q)
        (mfderiv (𝓡 n) (gI n) (fun z => e.tol9 (q.1, z)) q.2 (V q))) p :=
    ((he (p, p.2)).mfderiv (fun q z => e.tol9 (q.1, z)) Prod.snd
      contMDiffAt_snd (m := ∞) (by simp)).clm_apply_of_inCoordinates
        (b₁ := Prod.snd) (b₂ := e.tol9) hV (e.smooth p)
  have hp : Qn
      ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun w : TangentBundle (gI n) F.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal) w.proj
          (F.aou w.proj w.2)) := F.b5W
  apply ((hp _).comp p hd).congr_of_eventuallyEq
  exact Eventually.of_forall fun q => rfl
theorem u4X (e : aFv F T C) :
    Qn (gI n) ((𝓡 n).prod 𝓘(ℝ,
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : T.Point × C => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : C => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
        p.2 (e.ic8 p.1 p.2)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  apply e8z
  intro v
  apply e8z
  intro w
  let E := Qa ℝ (Fin n)
  let a := trivializationAt E (Qb (𝓡 n) : C → Type _) p.2
  have hx : p.2 ∈ a.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have aaL (z : E) : Qh (gI n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : T.Point × C => TotalSpace.mk' E q.2 (a.symmL ℝ q.2 z)) p := by
    have hc : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun y : C => TotalSpace.mk' E (E := Bundle.Trivial C E) y z) p.2 := by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := z)⟩
    exact ((a.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) hx).clm_bundle_apply hc).comp p
      contMDiffAt_snd
  have h := ((F.q8.contMDiff _).comp p (e.smooth p)).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial F.Point ℝ)
    (e.oN3 (aaL v))
    (e.oN3 (aaL w))
  have hh := (contMDiffAt_totalSpace.mp h).2
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (a.open_baseSet.mem_nhds hx)] with q hq
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial C ℝ) hq hq (by simp)]
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, ic8, ContinuousLinearMap.bilinearComp_apply]
  change F.q8.inner _ (e.da3 q.1 q.2 (a.symm q.2 v))
      (e.da3 q.1 q.2 (a.symm q.2 w)) =
    F.q8.inner _ (e.da3 q.1 q.2 (a.symmL ℝ q.2 v))
      (e.da3 q.1 q.2 (a.symmL ℝ q.2 w))
  rw [a.symmL_apply hq, a.symmL_apply hq]
end
end PoincareMT.aFv
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.Generalized.asS
theorem idy (n : ℕ) :
    aO1 n =
      (Measure.addHaarScalarFactor (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) : ℝ≥0∞) := by
  let μ : Measure (Qa ℝ (Fin n)) := Measure.hausdorffMeasure (n : ℝ)
  have u6W : 0 < μ (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
  have u6X : μ (Metric.ball 0 1) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Qa ℝ (Fin n)) 1).measure_lt_top).ne
  have hvalue : (volume : Measure (Qa ℝ (Fin n))) (Metric.ball 0 1) =
      (Measure.addHaarScalarFactor volume μ : ℝ≥0∞) * μ (Metric.ball 0 1) := by
    simpa only [ENNReal.smul_def, smul_eq_mul] using
      Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen
        (volume : Measure (Qa ℝ (Fin n))) μ
        (s := Metric.ball 0 1) Metric.isOpen_ball
  change (volume : Measure (Qa ℝ (Fin n))) (Metric.ball 0 1) /
    μ (Metric.ball 0 1) = _
  rw [hvalue, div_eq_mul_inv, ENNReal.mul_inv_cancel_right u6W.ne' u6X]
theorem gxw
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [Qs M] [Qz M] [T3Space M] (g : RiemannianMetric n M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qx (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    m7 g = Measure.euclideanHausdorffMeasure n := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change m7 g = Measure.euclideanHausdorffMeasure n
  rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def,
    ← idy]
  rfl
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
structure wN (n : ℕ) (X : Type u)
    [Qc X] (time : X → ℝ) (I : mO) where
  e9 : ald n X time I
  slices : ∀ t : ℝ, aFQ e9 t
  oZ : a83
  jN : b08 e9 oZ
  wC : arj e9 slices
  d7S : a0G wC
namespace wN
abbrev Point (G : wN n X time I) := G.e9.Point
abbrev Horizontal (G : wN n X time I) (p : G.Point) :=
  G.e9.Horizontal p
end wN
noncomputable def aD5 (G : wN n X time I)
    (γ : ℝ → G.Point) (v : ∀ τ, G.Horizontal (γ τ)) (τ : ℝ) : ℝ :=
  Real.sqrt τ * (afA G.wC (γ τ) +
    G.e9.q8.inner (γ τ) (v τ) (v τ))
structure zH (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) where
  akW : 0 ≤ τ₁
  ad4 : τ₁ < τ₂
  a0H : G.e9.rW x = T - τ₁
  bhl : G.e9.rW y = T - τ₂
  curve : ℝ → G.Point
  aTy : curve τ₁ = x
  aQy : curve τ₂ = y
  ay6 : ∀ τ ∈ Set.Icc τ₁ τ₂,
    G.e9.rW (curve τ) = T - τ
  bqM : Qj curve (Set.Icc τ₁ τ₂)
  a2Y : Qd (𝓘(ℝ, ℝ)) (gI n) 1 curve
    (Set.Ioo τ₁ τ₂)
  zP : ∀ τ, G.Horizontal (curve τ)
  a5B : ∀ τ ∈ Set.Ioo τ₁ τ₂,
    mfderiv (𝓘(ℝ, ℝ)) (gI n) curve τ (1 : ℝ) =
      -G.e9.ajt (curve τ) + (zP τ).val
  a7U : IntervalIntegrable
    (aD5 G curve zP) MeasureTheory.volume τ₁ τ₂
noncomputable def a0I (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) : ℝ → ℝ :=
  aD5 G p.curve p.zP
noncomputable def ag5 (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) : ℝ :=
  ∫ τ in τ₁..τ₂, a0I G p τ
def c0P (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) : Set ℝ :=
  {a | ∃ p : zH G T τ₁ τ₂ x y, ag5 G p = a}
def btD (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) : Prop :=
  (c0P G T τ₁ τ₂ x y).Nonempty ∧
    BddBelow (c0P G T τ₁ τ₂ x y)
def ajV {G : wN n X time I}
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) : Prop :=
  ∀ q : zH G T τ₁ τ₂ x y,
    ag5 G p ≤ ag5 G q
def ltG (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) : Prop :=
  ∃ p : zH G T τ₁ τ₂ x y, ajV p
noncomputable def aMx (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) : ℝ :=
  sInf (c0P G T τ₁ τ₂ x y)
noncomputable def aQx (G : wN n X time I)
    (T τ₁ τ₂ : ℝ) (x y : G.Point) : ℝ :=
  aMx G T τ₁ τ₂ x y / (2 * Real.sqrt τ₂)
noncomputable def azw (G : wN n X time I)
    (T τ₁ : ℝ) (x q : G.Point) : ℝ :=
  aQx G T τ₁ (T - G.e9.rW q) x q
noncomputable def aQB
    (G : wN n X time I)
    (f : G.Point → ℝ) (q : G.Point) : ℝ :=
  -(mvfderiv (gI n) f q) (G.e9.ajt q)
noncomputable def ct5
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y)
    (ltH : ℝ → ℝ) (s : ℝ) : ℝ :=
  -ltH s -
    afA G.wC (p.curve s) / s -
    2 * (mvfderiv (gI n)
      (fun q : G.Point => afA G.wC q) (p.curve s))
      (p.zP s).val +
    2 * arB G.wC (p.curve s)
      (p.zP s) (p.zP s)
noncomputable def bIY
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y)
    (ltH : ℝ → ℝ) : ℝ :=
  ∫ s in τ₁..τ₂,
    s * Real.sqrt s * ct5 G p ltH s
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def akR (D : aO g)
    (x : M) (u v w : Qb (𝓡 n) x) : ℝ :=
  D.j7 D.v9 x ![u, v, w] -
    D.j7 D.v9 x ![v, u, w]
noncomputable def aLs (D : aO g) (τ : ℝ)
    (x : M) (u v : Qb (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  D.agS D.v9 x ![u, v] -
    D.k8 D.aF x u v / 2 +
    (2 * (∑ k, ∑ l, D.jW x (b k) u (b l) v *
      D.e4 x (b k) (b l)) -
      ∑ k, D.e4 x u (b k) * D.e4 x (b k) v) +
    D.e4 x u v / (2 * τ)
theorem fkO (D : aO g)
    (x : M) (u v w : Qb (𝓡 n) x) :
    akR D x u v w = -akR D x v u w := by
  unfold akR
  ring
theorem wyo (D : aO g)
    (hD : D.adt)
    (x : M) (u v w : Qb (𝓡 n) x) :
    akR D x u v w + akR D x v w u + akR D x w u v = 0 := by
  unfold akR
  rw [D.cPG hD x v u w,
    D.cPG hD x w v u,
    D.cPG hD x u w v]
  ring
lemma dDD
    (D : aO g) (hD : D.adt) :
    vX (k := 3) (fun x v ↦ akR D x (v 0) (v 1) (v 2)) := by
  have hA := hD.2.2.1 2 D.v9 hD.2.1
  have he (x : M) (v : Fin 3 → Qb (𝓡 n) x) :
      ![v 0, v 1, v 2] = v := by
    ext i
    fin_cases i <;> rfl
  have hs (x : M) (v : Fin 3 → Qb (𝓡 n) x) :
      ![v 1, v 0, v 2] = v ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hp : (fun x (v : Fin 3 → Qb (𝓡 n) x) ↦
      akR D x (v 0) (v 1) (v 2)) =
      (fun x v ↦ D.j7 D.v9 x v -
        D.j7 D.v9 x (v ∘ Equiv.swap 0 1)) := by
    funext x v
    simp only [akR, he, hs]
  rw [hp]
  exact hA.sub (hA.perm (Equiv.swap 0 1))
lemma wyp (D : aO g) (hD : D.adt)
    (x : M) (u v : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    2 * (∑ k, ∑ l, D.jW x (b k) u (b l) v * D.e4 x (b k) (b l)) -
        (∑ k, D.e4 x u (b k) * D.e4 x (b k) v) =
      2 * (∑ k, ∑ l, D.jW x (b k) v (b l) u * D.e4 x (b k) (b l)) -
        (∑ k, D.e4 x v (b k) * D.e4 x (b k) u) := by
  let b := g.orthonormalBasis x
  have hs (a c : Qb (𝓡 n) x) : D.e4 x a c = D.e4 x c a :=
    (hD.2.2.2.1 x a c a c).2.2.2
  have hRm : (∑ k, ∑ l, D.jW x (b k) u (b l) v *
      D.e4 x (b k) (b l)) =
      ∑ k, ∑ l, D.jW x (b k) v (b l) u * D.e4 x (b k) (b l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [(hD.2.2.2.1 x (b l) u (b k) v).2.1, hs (b l) (b k)]
  have m5 : (∑ k, D.e4 x u (b k) * D.e4 x (b k) v) =
      ∑ k, D.e4 x v (b k) * D.e4 x (b k) u := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hs u (b k), hs (b k) v, mul_comm]
  dsimp only
  rw [hRm, m5]
lemma wyq
    (D : aO g) (hD : D.adt)
    (τ : ℝ) (x : M) (u v : Qb (𝓡 n) x) :
    aLs D τ x u v =
      D.agS D.v9 x ![u, v] + D.bhf x u v -
        D.k8 D.aF x u v / 2 +
        (∑ k, D.e4 x u (g.orthonormalBasis x k) *
          D.e4 x (g.orthonormalBasis x k) v) + D.e4 x u v / (2 * τ) := by
  have aCw (a b c d : Qb (𝓡 n) x) :
      D.jW x a b c d = D.jW x b a d c := by
    rw [(hD.2.2.2.1 x a b c d).2.1, (hD.2.2.2.1 x c d a b).1,
      (hD.2.2.2.1 x c d b a).2.1, (hD.2.2.2.1 x b a c d).1, neg_neg]
  unfold aLs aO.bhf
  simp_rw [aCw (g.orthonormalBasis x _) u (g.orthonormalBasis x _) v]
  ring
lemma wyr
    (hC : ai0.{u}) (J : Set ℝ) (F : bY n M J)
    (t : ℝ) (ht : t ∈ J) (τ : ℝ)
    (x : M) (u v : Qb (𝓡 n) x) :
    Qv (fun s ↦ (F.connection s).e4 x u v)
      (aLs (F.connection t) τ x u v +
        (F.connection t).k8 (F.connection t).aF x u v / 2 -
        (∑ k, (F.connection t).e4 x u ((F.metric t).orthonormalBasis x k) *
          (F.connection t).e4 x ((F.metric t).orthonormalBasis x k) v) -
        (F.connection t).e4 x u v / (2 * τ)) J t := by
  apply (hC.e4_evolution n M J F t ht x u v).congr_deriv
  rw [wyq (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t))]
  ring
lemma fTC
    (hC : ai0.{u}) (J : Set ℝ) (F : bY n M J)
    (t : ℝ) (ht : t ∈ J) :
    Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (F.connection t).aF := by
  have hs : Qn (𝓡 n) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞ (fun x : M ↦ (t, x)) :=
    (contMDiff_const (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (c := t)).prodMk
      (contMDiff_id (I := 𝓡 n))
  simpa only [Function.comp_def] using
    (hC.azp n M J F).comp_contMDiff (f := fun x : M ↦ (t, x))
      hs (fun x ↦ ⟨ht, Set.mem_univ x⟩)
theorem lJh
    (hC : ai0.{u}) (J : Set ℝ) (F : bY n M J)
    (t : ℝ) (ht : t ∈ J) (τ : ℝ)
    (x : M) (u v : Qb (𝓡 n) x) :
    aLs (F.connection t) τ x u v = aLs (F.connection t) τ x v u := by
  have hD := hC.acO n M (F.metric t) (F.connection t)
  have hH := (F.connection t).dL0
    (fTC hC J F t ht) x u v
  unfold aLs
  dsimp only
  rw [(F.connection t).tzB hD x u v, hH,
    wyp (F.connection t) hD x u v,
    (hD.2.2.2.1 x u v u v).2.2.2]
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma pig
    (F : bY n M J) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {s u : ℝ} (hs : s ∈ interior J) (hu : u ∈ I) :
    Qh (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ => (F.metric p.1).inner (γ p.2)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ p.2 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ p.2 1)) (s, u) := by
  have hg := (F.smooth (s, γ u) ⟨interior_subset hs, mem_univ _⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hs) univ_mem)
  have hbase : Qh (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun p : ℝ × ℝ => (p.1, γ p.2)) (s, u) :=
    contMDiffAt_fst.prodMk
    ((hγ u hu).contMDiffAt (hI.mem_nhds hu) |>.comp (s, u) contMDiffAt_snd)
  have hv : Qh (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((𝓡 n).prod (𝓡 n)) ∞
      (fun p : ℝ × ℝ => (⟨γ p.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ p.2 1⟩ :
        TotalSpace (Qa ℝ (Fin n)) (Qb (𝓡 n)))) (s, u) :=
    ((Poincare.Manifold.nLO hI hγ u hu).contMDiffAt
      (hI.mem_nhds hu)).comp (s, u) contMDiffAt_snd
  have h := (hg.comp (s, u) hbase).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hv hv
  exact (contMDiffAt_totalSpace.mp h).2
theorem woq
    (F : bY n M J) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    {s u : ℝ} (hs : s ∈ interior J) (hu : u ∈ I) :
    Jc (fun p : ℝ × ℝ => (F.metric p.1).cV (γ p.2)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ p.2 1)) (s, u) :=
  Real.continuous_sqrt.continuousAt.comp
    (pig F hI hγ hs hu).continuousAt
theorem lHc
    (F : bY n M J) {γ : ℝ → M} {I : Set ℝ} {a b t : ℝ}
    (hab : a ≤ b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (ht : t ∈ interior J)
    (abx : ∀ u ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1 ≠ 0) :
    Qr (fun s => ∫ u in a..b,
      (F.metric s).cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1))
      (∫ u in a..b, -(F.connection t).e4 (γ u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) /
        (F.metric t).cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)) t := by
  let v := fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1
  let G := fun s u => (F.metric s).inner (γ u) (v u) (v u)
  let speed := fun s u => Real.sqrt (G s u)
  let ioH := fun s u => deriv (fun r => G r u) s / (2 * Real.sqrt (G s u))
  obtain ⟨α, β, aTf, wor, hwin⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (isOpen_interior.mem_nhds ht)
  have htopen : t ∈ Ioo α β := by
    simpa only [interior_Icc] using mem_interior_iff_mem_nhds.mpr wor
  let K : Set (ℝ × ℝ) := Icc α β ×ˢ Icc a b
  have hG : ∀ p ∈ K, Qh (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ => G q.1 q.2) p := by
    intro p hp
    exact pig F hI hγ (hwin hp.1) (hsub hp.2)
  have hpos : ∀ s, ∀ u ∈ Icc a b, 0 < G s u := by
    intro s u hu
    exact (F.metric s).pos (γ u) (v u) (abx u hu)
  have oM : Qj (fun p : ℝ × ℝ => speed p.1 p.2) K :=
    fun p hp => Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (hG p hp).continuousAt.continuousWithinAt
  have djF : Qj (fun p : ℝ × ℝ => ioH p.1 p.2) K := by
    intro p hp
    exact ((Poincare.Manifold.cNZ (hG p hp)).continuousAt.div
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
        (hG p hp).continuousAt))
      (ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hpos p.1 p.2 hp.2))))).continuousWithinAt
  have sO : ∀ s ∈ Icc α β, Qj (speed s) (Icc a b) := by
    intro s hs
    have u7 : Qj (fun u : ℝ => (s, u)) (Icc a b) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hc := oM.comp u7 (fun u hu => show (s, u) ∈ K from ⟨hs, hu⟩)
    exact hc
  have c8R : ∀ s ∈ Icc α β, Qj (ioH s) (Icc a b) := by
    intro s hs
    have u7 : Qj (fun u : ℝ => (s, u)) (Icc a b) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hc := djF.comp u7 (fun u hu => show (s, u) ∈ K from ⟨hs, hu⟩)
    exact hc
  have hpoint : ∀ s ∈ Ioo α β, ∀ u ∈ Icc a b,
      Qr (fun r => speed r u) (ioH s u) s := by
    intro s hs u hu
    have d7 := (F.equation s (interior_subset (hwin ⟨hs.1.le, hs.2.le⟩))
      (γ u) (v u) (v u)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp (hwin ⟨hs.1.le, hs.2.le⟩))
    exact d7.differentiableAt.hasDerivAt.sqrt (ne_of_gt (hpos s u hu))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn djF
  have hkey := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := speed) (F' := ioH) (x₀ := t)
    (bound := fun _ => C) (s := Ioo α β) (Ioo_mem_nhds htopen.1 htopen.2)
    (eventually_of_mem (Ioo_mem_nhds htopen.1 htopen.2) (fun s hs => by
      rw [uIoc_of_le hab]
      exact ((sO s ⟨hs.1.le, hs.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc))
    ((sO t aTf).intervalIntegrable_of_Icc hab)
    (by
      rw [uIoc_of_le hab]
      exact ((c8R t aTf).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
    (Eventually.of_forall (fun u hu s hs => by
      rw [uIoc_of_le hab] at hu
      exact hC (s, u) ⟨⟨hs.1.le, hs.2.le⟩, ⟨hu.1.le, hu.2⟩⟩))
    intervalIntegrable_const
    (Eventually.of_forall (fun u hu s hs => by
      rw [uIoc_of_le hab] at hu
      exact hpoint s hs u ⟨hu.1.le, hu.2⟩))
  apply hkey.2.congr_deriv
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  dsimp only [ioH, G, v]
  rw [(F.equation t (interior_subset ht) (γ u)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht) |>.deriv]
  dsimp only [RiemannianMetric.cV]
  ring
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma wnk
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt) (x : M)
    (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x)) :
    D.aF x =
      ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  have h := cew (c8T A)
    b (g.orthonormalBasis x)
  change (∑ a, c8T A (g.orthonormalBasis x a) (g.orthonormalBasis x a)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
      c8T A (b i) (b j) at h
  simpa only [aO.aF, jot, ← hA,
    aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h
private lemma wnl
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hD : (F.connection t).adt)
    (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x)) :
    Qr
      (fun s => Real.sqrt (Matrix.of (fun i j => (F.metric s).inner x (b i) (b j))).det)
      (-(F.connection t).aF x *
        Real.sqrt (Matrix.of (fun i j => (F.metric t).inner x (b i) (b j))).det) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let G := fun s => Matrix.of (fun i j => (F.metric s).inner x (b i) (b j))
  let G' := Matrix.of (fun i j => -2 * (F.connection t).e4 x (b i) (b j))
  have hpos : 0 < (G t).det :=
    (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos
  have hd := Poincare.Matrix.phQ G G' t
    (fun i j => (F.equation t (interior_subset ht) x (b i) (b j)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)) hpos
  have hscalar := wnk (F.connection t) hD x b
  have hsymm (i j : Fin n) :
      (F.connection t).e4 x (b j) (b i) =
        (F.connection t).e4 x (b i) (b j) :=
    (hD.2.2.2.1 x (b j) (b i) (b j) (b i)).2.2.2
  have htrace : Matrix.trace ((G t)⁻¹ * G') =
      -2 * (F.connection t).aF x := by
    rw [hscalar]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, G', Matrix.of_apply,
      hsymm, Finset.mul_sum]
    dsimp only [G]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [htrace] at hd
  convert hd using 1
  ring
theorem pg0
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hD : (F.connection t).adt)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qr (fun s => (F.metric s).zR f x)
      (-(F.connection t).aF (f x) *
        (F.metric t).zR f x) t := by
  let L : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  let e := LinearEquiv.ofInjectiveEndo L hi
  let b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) (f x)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map e
  have hb (i : Fin n) : b i =
      mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ i) := rfl
  simpa only [RiemannianMetric.zR, hb] using
    F.wnl ht (f x) hD b
private lemma wnm
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f x)
    (v w : Qa ℝ (Fin n)) :
    Qq ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      (F.metric p.1).inner (f p.2) (mfderiv (𝓡 n) (𝓡 n) f p.2 v)
        (mfderiv (𝓡 n) (𝓡 n) f p.2 w)) (t, x) := by
  have hg := (F.smooth (t, f x) ⟨interior_subset ht, mem_univ _⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) Filter.univ_mem)
  have hp : Qh (𝓘(ℝ, ℝ).prod (𝓡 n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, f p.2)) (t, x) :=
    contMDiffAt_fst.prodMk (hf.comp (t, x) contMDiffAt_snd)
  have hv (v : Qa ℝ (Fin n)) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun p : ℝ × Qa ℝ (Fin n) =>
          Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (f p.2)
            (mfderiv (𝓡 n) (𝓡 n) f p.2 v)) (t, x) :=
    (RiemannianMetric.ceO hf v).comp
      (t, x) contMDiffAt_snd
  have h := (hg.comp (t, x) hp).clm_bundle_apply₂ (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ) (hv v) (hv w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
  exact hh.contDiffAt
lemma jLK
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f x)
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qq ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      (F.metric p.1).zR f p.2) (t, x) := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := fun p : ℝ × Qa ℝ (Fin n) =>
    Matrix.of (fun i j => (F.metric p.1).inner (f p.2)
      (mfderiv (𝓡 n) (𝓡 n) f p.2 (b i)) (mfderiv (𝓡 n) (𝓡 n) f p.2 (b j)))
  have hdet : Qq ℝ ∞ (fun p => (G p).det) (t, x) := by
    have heq : (fun p => (G p).det) = fun p =>
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, G p (σ i) i := by
      funext p
      simp [Matrix.det_apply, Units.smul_def]
    rw [heq]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun i _ => F.wnm ht hf _ _
  exact hdet.sqrt ((F.metric t).jjf (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap hi)
theorem wnn
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hD : (F.connection t).adt)
    (f : Qa ℝ (Fin n) → M) {K L : Set (Qa ℝ (Fin n))}
    (hK : MeasurableSet K) (hL : Qm L) (hKL : K ⊆ L)
    (hf : ∀ x ∈ L, Qh (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ x ∈ L, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qr (fun s => ∫ x in K, (F.metric s).zR f x)
      (∫ x in K, -(F.connection t).aF (f x) *
        (F.metric t).zR f x) t := by
  let ρ := fun p : ℝ × Qa ℝ (Fin n) =>
    (F.metric p.1).zR f p.2
  let q := fun s x => fderiv ℝ ρ (s, x) (1, 0)
  have hsmooth (s : ℝ) (hs : s ∈ interior J) (x : Qa ℝ (Fin n))
      (hx : x ∈ L) : Qq ℝ ∞ ρ (s, x) :=
    F.jLK hs (hf x hx) (hi x hx)
  have hρ (s : ℝ) (hs : s ∈ interior J) : Qj (fun x => ρ (s, x)) L := by
    intro x hx
    exact ((hsmooth s hs x hx).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hq : Qj (fun p : ℝ × Qa ℝ (Fin n) => q p.1 p.2)
      (interior J ×ˢ L) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact (((hsmooth s hs x hx).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hqs (s : ℝ) (hs : s ∈ interior J) : Qj (q s) L :=
    hq.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs, hx⟩)
  have hd (s : ℝ) (hs : s ∈ interior J) (x : Qa ℝ (Fin n))
      (hx : x ∈ L) : Qr (fun r => ρ (r, x)) (q s x) s := by
    exact ((hsmooth s hs x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  have hcl : Metric.closedBall t (r / 2) ⊆ interior J :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (r / 2)).prod hL).exists_bound_of_continuousOn
    (hq.mono (prod_mono hcl Subset.rfl))
  have hbound : Integrable (fun _ : Qa ℝ (Fin n) => C)
      (volume.restrict K) := integrableOn_const
        (lt_of_le_of_lt (measure_mono hKL) hL.measure_lt_top).ne
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ρ (s, x)) (F' := q) (μ := volume.restrict K)
    (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t (by positivity : 0 < r / 2))
    (by
      filter_upwards [isOpen_interior.mem_nhds ht] with s hs
      exact ((hρ s hs).mono hKL).aestronglyMeasurable hK)
    (((hρ t ht).integrableOn_compact hL).mono_set hKL)
    (((hqs t ht).mono hKL).aestronglyMeasurable hK)
    (by
      filter_upwards [ae_restrict_mem hK] with x hx
      intro s hs
      exact hC (s, x) ⟨hs, hKL hx⟩)
    hbound
    (by
      filter_upwards [ae_restrict_mem hK] with x hx
      intro s hs
      exact hd s (hcl hs) x (hKL hx))).2
  apply hint.congr_deriv
  apply setIntegral_congr_fun hK
  intro x hx
  exact (hd t ht x (hKL hx)).unique
    (F.pg0 ht hD f x (hi x (hKL hx)))
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace Poincare.Geometry.bY.ad8
open PoincareMT
def asr
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] {J K : Set ℝ}
    (F : bY n M J) (hKJ : K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) : bY n M K where
  metric := F.metric
  connection := F.connection
  interval := hK
  nontrivial := hne
  smooth := F.smooth.mono (Set.prod_mono hKJ (Subset.refl _))
  equation t ht x v w := (F.equation t (hKJ ht) x v w).mono hKJ
theorem lGP
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (jo : ai0.{u})
    (J : Set ℝ) (F : bY n M J) (x : M) :
    Qu ℝ ∞ (fun t ↦ (F.connection t).aF x) J := by
  exact ((jo.azp n M J F).comp
    (contMDiffOn_id.prodMk contMDiffOn_const)
    (fun t ht ↦ ⟨ht, mem_univ x⟩)).contDiffOn
theorem phl
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (jo : ai0.{u})
    (F : bY n M (Iic 0)) (x : M) :
    Qj (fun t ↦
      (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x) (Iic 0) := by
  have h := (lGP jo (Iic 0) F x).continuousOn_derivWithin
    (uniqueDiffOn_Iic 0) (by simp)
  apply h.congr
  intro t ht
  exact ((jo.ay4 n M (Iic 0) F t ht x).derivWithin
    (uniqueDiffOn_Iic 0 t ht)).symm
theorem inV
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] {J : Set ℝ}
    (F : bY n M J) (x : M) (v w : Qb (𝓡 n) x) :
    Qu ℝ ∞ (fun t ↦ (F.metric t).inner x v w) J := by
  have h := F.smooth.comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
    (fun t ht ↦ ⟨ht, mem_univ x⟩)
  have heval := h.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (contMDiffOn_const (c := Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x v))
    (contMDiffOn_const (c := Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x w))
  intro t ht
  have hpoint := heval t ht
  simp only [Bundle.contMDiffWithinAt_totalSpace] at hpoint
  exact hpoint.2.contDiffWithinAt
set_option backward.isDefEq.respectTransparency false in
theorem lGQ
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (jo : ai0.{u})
    (J : Set ℝ) (F : bY n M J) (x : M)
    (v : Qb (𝓡 n) x) :
    Qj (fun t ↦ mvfderiv (𝓡 n)
      (fun y ↦ (F.connection t).aF y) x v) J := by
  intro t ht
  have aox := jo.azp n M J F (t, x) ⟨ht, mem_univ x⟩
  have hd := ContMDiffWithinAt.mfderivWithin (m := 0)
    (f := fun t y ↦ (F.connection t).aF y) (g := fun _ ↦ x)
    aox contMDiffWithinAt_const ht (fun _ _ ↦ mem_univ x)
    (by simp) uniqueMDiffOn_univ
  let v' : Qa ℝ (Fin n) := v
  have hv : Qw (𝓘(ℝ, ℝ)) (𝓘(ℝ, Qa ℝ (Fin n))) 0
      (fun _ : ℝ ↦ v') J t := contMDiffWithinAt_const
  have heval := hd.clm_apply hv
  have heq : ∀ s : ℝ, mvfderiv (𝓡 n)
      (fun y ↦ (F.connection s).aF y) x v =
      inTangentCoordinates (𝓡 n) (𝓘(ℝ, ℝ)) (fun _ : ℝ ↦ x)
        (fun s ↦ (F.connection s).aF x)
        (fun s ↦ mfderivWithin (𝓡 n) (𝓘(ℝ, ℝ))
          (fun y ↦ (F.connection s).aF y) univ x) t s v := by
    intro s
    rw [inTangentCoordinates_eq (x₀ := t) (x := s) _ _ _
      (mem_chart_source _ _) (show (F.connection s).aF x ∈
        (chartAt ℝ ((F.connection t).aF x)).source from mem_univ _)]
    simp only [tangentBundleCore_coordChange_model_space, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply]
    rw [(tangentBundleCore (𝓡 n) M).coordChange_self _ _ (mem_achart_source _ _)]
    rw [mfderivWithin_univ]
    rfl
  exact heval.continuousWithinAt.congr (fun s _ ↦ heq s) (heq t)
theorem lGR
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (F : bY n M (Iic 0)) (x : M) (v w : Qb (𝓡 n) x) :
    Qj (fun t ↦ (F.connection t).e4 x v w) (Iic 0) := by
  have h := (inV F x v w).continuousOn_derivWithin
    (uniqueDiffOn_Iic 0) (by simp)
  apply (h.div_const (-2)).congr
  intro t ht
  dsimp only
  rw [(F.equation t ht x v w).derivWithin (uniqueDiffOn_Iic 0 t ht)]
  ring
theorem evs
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (jo : ai0.{u})
    (J : Set ℝ) (F : bY n M J) (x : M) :
    Qj (fun t ↦ (F.connection t).aF x) J := by
  have aox : Qj
      (fun p : ℝ × M ↦ (F.connection p.1).aF p.2)
      (J ×ˢ (Set.univ : Set M)) :=
    (jo.azp n M J F).continuousOn
  have abf : Qj (fun t : ℝ ↦ (t, x)) J :=
    continuousOn_id.prodMk continuousOn_const
  have hmap : MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ (Set.univ : Set M)) := by
    intro t ht
    exact ⟨ht, mem_univ x⟩
  change Qj
    ((fun p : ℝ × M ↦ (F.connection p.1).aF p.2) ∘
      (fun t : ℝ ↦ (t, x))) J
  exact aox.comp abf hmap
theorem phm
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (jo : ai0.{u})
    (J : Set ℝ) (F : bY n M J) (γ : ℝ → M)
    {a b : ℝ} (hab : Set.Icc a b ⊆ J)
    (hγ : Qj γ (Set.Icc a b)) :
    Qj
      (fun t ↦ (F.connection t).aF (γ t)) (Set.Icc a b) := by
  have aox : Qj
      (fun p : ℝ × M ↦ (F.connection p.1).aF p.2)
      (J ×ˢ (Set.univ : Set M)) :=
    (jo.azp n M J F).continuousOn
  have abf : Qj (fun t : ℝ ↦ (t, γ t)) (Set.Icc a b) :=
    continuousOn_id.prodMk hγ
  have hmap : MapsTo (fun t : ℝ ↦ (t, γ t)) (Set.Icc a b)
      (J ×ˢ (Set.univ : Set M)) := by
    intro t ht
    exact ⟨hab ht, mem_univ (γ t)⟩
  change Qj
    ((fun p : ℝ × M ↦ (F.connection p.1).aF p.2) ∘
      (fun t : ℝ ↦ (t, γ t))) (Set.Icc a b)
  exact aox.comp abf hmap
end Poincare.Geometry.bY.ad8
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem cf3
    {g : RiemannianMetric n M} (D : aO g)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z =
      D.jW x w z u v := by
  obtain ⟨U₁, hU₁, hu⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) u
  obtain ⟨U₂, hU₂, hv⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) v
  obtain ⟨U₃, hU₃, hw⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) w
  obtain ⟨U₄, hU₄, hz⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) z
  obtain ⟨U, hU, hUopen, hx⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ (Filter.inter_mem hU₃ hU₄)))
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) w
  let W := FiberBundle.extend (Qa ℝ (Fin n)) z
  let S := fun A : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U
  have hX : S X := hu.mono fun _ hy => (hU hy).1
  have hY : S Y := hv.mono fun _ hy => (hU hy).2.1
  have hZ : S Z := hw.mono fun _ hy => (hU hy).2.2.1
  have hW : S W := hz.mono fun _ hy => (hU hy).2.2.2
  let P := fun (A B C E : (y : M) → Qb (𝓡 n) y) =>
    g.inner x (D.abO A B C x) (E x)
  have lzb (A B C E : (y : M) → Qb (𝓡 n) y) :
      P A B C E = -P B A C E := by
    simpa only [P, map_neg, neg_apply] using congrArg (fun v => g.inner x v (E x))
      (bLa D A B C x)
  have fRa (A B C E : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) :
      P A B C E = -P A B E C := by
    have h := gA5 D hUopen A B C E hA hB hC hE hx
    rw [g.symm x (C x) (D.abO A B E x)] at h
    exact h
  have cuj (A B C E : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      P A B C E + P B C A E + P C A B E = 0 := by
    have h := congrArg (fun v => g.inner x v (E x))
      (o34 D hUopen A B C hA hB hC hx)
    simpa only [P, map_add, add_apply, map_zero, zero_apply] using h
  have hpair (A B C E : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hE : S E) :
      P A B C E = P C E A B := by
    have h₁ := cuj A B C E hA hB hC
    have h₂ := cuj B C E A hB hC hE
    have h₃ := cuj C A E B hC hA hE
    have h₄ := cuj E B A C hE hB hA
    rw [fRa B C A E hB hC hA hE, fRa C A B E hC hA hB hE] at h₁
    rw [fRa C E B A hC hE hB hA, fRa E B C A hE hB hC hA] at h₂
    rw [fRa A E C B hA hE hC hB, lzb E C A B] at h₃
    rw [lzb B A E C, fRa A B E C hA hB hE hC, neg_neg] at h₄
    linarith only [h₁, h₂, h₃, h₄]
  have h := hpair X Y W Z hX hY hW hZ
  rw [lzb W Z X Y, fRa Z W X Y hZ hW hX hY, neg_neg] at h
  delta aO.jW aO.curvature
  simpa only [P, X, Y, Z, W, FiberBundle.extend_apply_self] using h
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ikC {g : RiemannianMetric n M}
    (D : aO g) (x : M)
    (u v z w : Qb (𝓡 n) x) :
    g.inner x (D.curvature x u v z) w =
      -g.inner x z (D.curvature x u v w) := by
  obtain ⟨U, hU, hu⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) u
  obtain ⟨V, hV, hv⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) v
  obtain ⟨Z, hZ, hz⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) z
  obtain ⟨W, hW, hw⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) w
  obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hU (Filter.inter_mem hV (Filter.inter_mem hZ hW)))
  have h := gA5 D hSopen
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.extend (Qa ℝ (Fin n)) z)
    (FiberBundle.extend (Qa ℝ (Fin n)) w)
    (hu.mono fun _ hy => (hS hy).1)
    (hv.mono fun _ hy => (hS hy).2.1)
    (hz.mono fun _ hy => (hS hy).2.2.1)
    (hw.mono fun _ hy => (hS hy).2.2.2) hxS
  simp only [FiberBundle.extend_apply_self] at h
  exact h
theorem cmH {g : RiemannianMetric n M}
    (D : aO g) (x : M) :
    ∃ R : Qb (𝓡 n) x →ₗ[ℝ]
        Qb (𝓡 n) x →ₗ[ℝ]
        Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x,
      ∀ u v w, R u v w = D.curvature x u v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hB (z : Qb (𝓡 n) x) :
      ∃ B : Qb (𝓡 n) x →L[ℝ]
          Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
        ∀ u v, B u v = D.curvature x u v z := by
    obtain ⟨U, hU, hz⟩ :=
      FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n)
        (Qa ℝ (Fin n)) z
    obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp hU
    refine ⟨TensorialAt.mkHom₂
      (fun X Y => D.abO X Y
        (FiberBundle.extend (Qa ℝ (Fin n)) z) x) x
      (fun Y _ => dNC D hSopen Y _ (hz.mono hS) hxS)
      (fun X _ => goQ D hSopen X _ (hz.mono hS) hxS), ?_⟩
    intro u v
    rfl
  let Q (u v : Qb (𝓡 n) x) :
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x := {
    toFun := D.curvature x u v
    map_add' := by
      intro z z'
      apply ext_inner_right ℝ
      intro w
      change g.inner x (D.curvature x u v (z + z')) w =
        g.inner x (D.curvature x u v z + D.curvature x u v z') w
      simp only [map_add, add_apply, ikC, neg_add]
    map_smul' := by
      intro c z
      apply ext_inner_right ℝ
      intro w
      change g.inner x (D.curvature x u v (c • z)) w =
        g.inner x (c • D.curvature x u v z) w
      simp only [ikC, map_smul, smul_apply, smul_neg] }
  refine ⟨LinearMap.mk₂ ℝ Q ?_ ?_ ?_ ?_, ?_⟩
  · intro u u' v
    ext z
    obtain ⟨B, hB⟩ := hB z
    change D.curvature x (u + u') v z = D.curvature x u v z + D.curvature x u' v z
    rw [← hB, ← hB, ← hB, map_add, add_apply]
  · intro c u v
    ext z
    obtain ⟨B, hB⟩ := hB z
    change D.curvature x (c • u) v z = c • D.curvature x u v z
    rw [← hB, ← hB, map_smul, smul_apply]
  · intro u v v'
    ext z
    obtain ⟨B, hB⟩ := hB z
    change D.curvature x u (v + v') z = D.curvature x u v z + D.curvature x u v' z
    rw [← hB, ← hB, ← hB, map_add]
  · intro c u v
    ext z
    obtain ⟨B, hB⟩ := hB z
    change D.curvature x u (c • v) z = c • D.curvature x u v z
    rw [← hB, ← hB, map_smul]
  · intro u v z
    rfl
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
noncomputable section
universe u
namespace PoincareMT.dSz
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "Vec" => EuclideanSpace ℝ (Fin n)
def aXk (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
    (Y : (x : M) → Qb (𝓡 n) x) :
    (x : M) → Qb (𝓡 n) x :=
  VectorField.mpullback (𝓡 n) (𝓡 n) Φ Y
theorem lzE (Φ : Qy (𝓡 n) (𝓡 n) M M ∞) (x : M) :
    (mfderiv (𝓡 n) (𝓡 n) Φ x).IsInvertible := by
  exact ⟨Φ.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
theorem dbZ (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
    (Y : (x : M) → Qb (𝓡 n) x) (x : M) :
    mfderiv (𝓡 n) (𝓡 n) Φ x (aXk Φ Y x) = Y (Φ x) := by
  exact (lzE Φ x).self_apply_inverse _
theorem jHO
    (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
    {Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x)) :
    Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec))
      (T% (aXk Φ Y)) x := by
  exact hY.mpullback_vectorField (Φ.contMDiffAt) (lzE Φ x)
    (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
theorem fRf
    (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
    {Y : (x : M) → Qb (𝓡 n) x} {U : Set M}
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% Y) U) :
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞
      (T% (aXk Φ Y)) (Φ ⁻¹' U) :=
  hY.mpullback_vectorField_preimage Φ.contMDiff
    (fun x _ => lzE Φ x) (by simp)
theorem jHP
    (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% X) (Φ x))
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x)) :
    aXk Φ (VectorField.mlieBracket (𝓡 n) X Y) x =
      VectorField.mlieBracket (𝓡 n) (aXk Φ X) (aXk Φ Y) x := by
  letI : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞)
      (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact VectorField.mpullback_mlieBracket hX hY (Φ.contMDiffAt)
    (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
variable (g : RiemannianMetric n M)
  (Φ : Qy (𝓡 n) (𝓡 n) M M ∞)
theorem o4Y
    (hsmooth : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (Y Z : (x : M) → Qb (𝓡 n) x) (x : M) :
    (aOU g Φ hsmooth).inner x (aXk Φ Y x) (aXk Φ Z x) =
      g.inner (Φ x) (Y (Φ x)) (Z (Φ x)) := by
  rw [eRu, dbZ, dbZ]
theorem lzF
    (hsmooth : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (X Y Z : (x : M) → Qb (𝓡 n) x) {x : M}
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x))
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Z) (Φ x)) :
    mvfderiv (𝓡 n) (fun y => (aOU g Φ hsmooth).inner y
        (aXk Φ Y y) (aXk Φ Z y)) x (aXk Φ X x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) (Φ x) (X (Φ x)) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hpair : Qi (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (Y y) (Z y)) (Φ x) := hY.inner_bundle hZ
  have heq : (fun y => (aOU g Φ hsmooth).inner y
      (aXk Φ Y y) (aXk Φ Z y)) =
      (fun y => g.inner y (Y y) (Z y)) ∘ Φ := by
    funext y
    exact o4Y g Φ hsmooth Y Z y
  rw [heq, mvfderiv_comp_apply x hpair (Φ.mdifferentiable (by simp) x),
    dbZ]
theorem lzG
    (hsmooth : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (D : aO g) (P : aO (aOU g Φ hsmooth))
    (X Y : (x : M) → Qb (𝓡 n) x) {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% X) (Φ x))
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x)) :
    mfderiv (𝓡 n) (𝓡 n) Φ x
      (P.connection (aXk Φ Y) x (aXk Φ X x)) =
      D.connection Y (Φ x) (X (Φ x)) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro z
  let Z : (y : M) → Qb (𝓡 n) y := FiberBundle.extend Vec z
  have hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Z) (Φ x) :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) Vec z
  have hZx : Z (Φ x) = z := FiberBundle.extend_apply_self Vec z
  have hp := P.eRv (aXk Φ X) (aXk Φ Y) (aXk Φ Z)
    (jHO Φ hX) (jHO Φ hY)
    (jHO Φ hZ)
  have hg := D.eRv X Y Z hX hY hZ
  rw [lzF g Φ hsmooth X Y Z hY hZ,
    lzF g Φ hsmooth Y Z X hZ hX,
    lzF g Φ hsmooth Z X Y hX hY,
    ← jHP Φ hX hY,
    ← jHP Φ hX hZ,
    ← jHP Φ hY hZ] at hp
  simp_rw [o4Y g Φ hsmooth] at hp
  rw [eRu] at hp
  rw [dbZ, hZx] at hp
  rw [hZx] at hg
  change g.inner (Φ x)
      (mfderiv (𝓡 n) (𝓡 n) Φ x
        (P.connection (aXk Φ Y) x (aXk Φ X x))) z =
    g.inner (Φ x) (D.connection Y (Φ x) (X (Φ x))) z
  linarith only [hp, hg]
theorem vSE
    (dCX : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (D : aO g) (P : aO (aOU g Φ dCX))
    (X Y : (x : M) → Qb (𝓡 n) x) {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% X) (Φ x))
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x)) :
    aXk Φ (fun y => D.connection Y y (X y)) x =
      P.connection (aXk Φ Y) x (aXk Φ X x) := by
  apply (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  change mfderiv (𝓡 n) (𝓡 n) Φ x
      (aXk Φ (fun y => D.connection Y y (X y)) x) =
    mfderiv (𝓡 n) (𝓡 n) Φ x (P.connection (aXk Φ Y) x (aXk Φ X x))
  rw [dbZ]
  exact (lzG g Φ dCX D P X Y hX hY).symm
theorem ikY
    (dCX : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (D : aO g) (P : aO (aOU g Φ dCX))
    (Y : (x : M) → Qb (𝓡 n) x) {x : M}
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% Y) (Φ x))
    (v : Qb (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 n) Φ x (P.connection (aXk Φ Y) x v) =
      D.connection Y (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v) := by
  let X : (y : M) → Qb (𝓡 n) y :=
    FiberBundle.extend Vec (mfderiv (𝓡 n) (𝓡 n) Φ x v)
  have hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% X) (Φ x) :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) Vec _
  have hXx : X (Φ x) = mfderiv (𝓡 n) (𝓡 n) Φ x v := FiberBundle.extend_apply_self Vec _
  have hpX : aXk Φ X x = v := by
    apply (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
    exact (dbZ Φ X x).trans hXx
  simpa only [hpX, hXx] using lzG g Φ dCX D P X Y hX hY
theorem vSF
    (dCX : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (D : aO g) (P : aO (aOU g Φ dCX))
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% Z) U)
    {x : M} (hx : Φ x ∈ U) :
    mfderiv (𝓡 n) (𝓡 n) Φ x
      (P.abO (aXk Φ X) (aXk Φ Y) (aXk Φ Z) x) =
        D.abO X Y Z (Φ x) := by
  have hpre : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
  have hpx : x ∈ Φ ⁻¹' U := hx
  have hpZ := fRf Φ hZ
  have hmd (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% A) U)
      {y : M} (hy : y ∈ U) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have kJ (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% B) U) :
      mfderiv (𝓡 n) (𝓡 n) Φ x
        (P.connection (fun y => P.connection (aXk Φ Z) y (aXk Φ B y)) x
          (aXk Φ A x)) =
        D.connection (fun y => D.connection Z y (B y)) (Φ x) (A (Φ x)) := by
    have hDZ := D.baN hU B Z hB hZ
    have vSG := fRf Φ hDZ
    have hPZ := P.baN hpre (aXk Φ B) (aXk Φ Z)
      (fRf Φ hB) hpZ
    have hconn :
        P.connection (fun y => P.connection (aXk Φ Z) y (aXk Φ B y)) x =
          P.connection (aXk Φ (fun y => D.connection Z y (B y))) x := by
      apply P.connection.isCovariantDerivativeOn.congr_of_eqOn
        ((hPZ.contMDiffAt (hpre.mem_nhds hpx)).mdifferentiableAt (by simp))
        ((vSG.contMDiffAt (hpre.mem_nhds hpx)).mdifferentiableAt (by simp))
        (hpre.mem_nhds hpx)
      intro y hy
      exact (vSE g Φ dCX D P B Z (hmd B hB hy) (hmd Z hZ hy)).symm
    rw [hconn]
    exact lzG g Φ dCX D P A _ (hmd A hA hx) (hmd _ hDZ hx)
  have a3X : mfderiv (𝓡 n) (𝓡 n) Φ x
      (VectorField.mlieBracket (𝓡 n) (aXk Φ X) (aXk Φ Y) x) =
        VectorField.mlieBracket (𝓡 n) X Y (Φ x) := by
    rw [← jHP Φ (hmd X hX hx) (hmd Y hY hx), dbZ]
  unfold aO.abO
  rw [map_sub, map_sub, kJ X Y hX hY, kJ Y X hY hX,
    ikY g Φ dCX D P Z (hmd Z hZ hx), a3X]
theorem o4V
    (dCX : Qn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Vec →L[ℝ] Vec →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Vec →L[ℝ] Vec →L[ℝ] ℝ) x (cgQ g Φ x)))
    (D : aO g) (P : aO (aOU g Φ dCX))
    (x : M) (u v w : Qb (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 n) Φ x (P.curvature x u v w) =
      D.curvature (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x u)
        (mfderiv (𝓡 n) (𝓡 n) Φ x v) (mfderiv (𝓡 n) (𝓡 n) Φ x w) := by
  let A := Φ.mfderivToContinuousLinearEquiv (by simp) x
  let X := FiberBundle.extend Vec (A u)
  let Y := FiberBundle.extend Vec (A v)
  let Z := FiberBundle.extend Vec (A w)
  obtain ⟨Ux, hUx, hX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) Vec (A u)
  obtain ⟨Uy, hUy, hY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) Vec (A v)
  obtain ⟨Uz, hUz, hZ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) Vec (A w)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hUx (inter_mem hUy hUz))
  have hXU : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% X) U :=
    hX.mono (fun _ hy => (hUsub hy).1)
  have hYU : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% Y) U :=
    hY.mono (fun _ hy => (hUsub hy).2.1)
  have hZU : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Vec)) ∞ (T% Z) U :=
    hZ.mono (fun _ hy => (hUsub hy).2.2)
  have hpX : aXk Φ X x = u := by
    apply A.injective
    exact (dbZ Φ X x).trans (FiberBundle.extend_apply_self Vec _)
  have hpY : aXk Φ Y x = v := by
    apply A.injective
    exact (dbZ Φ Y x).trans (FiberBundle.extend_apply_self Vec _)
  have hpZ : aXk Φ Z x = w := by
    apply A.injective
    exact (dbZ Φ Z x).trans (FiberBundle.extend_apply_self Vec _)
  have o4Z := bY.Local.bSd P (hU.preimage Φ.continuous)
    (aXk Φ X) (aXk Φ Y) (aXk Φ Z)
    (fRf Φ hXU) (fRf Φ hYU) (fRf Φ hZU)
    (show x ∈ Φ ⁻¹' U from hxU)
  rw [hpX, hpY, hpZ] at o4Z
  rw [o4Z, vSF g Φ dCX D P hU X Y Z hXU hYU hZU hxU,
    ← bY.Local.bSd D hU X Y Z hXU hYU hZU hxU]
  simp only [X, Y, Z, FiberBundle.extend_apply_self, A,
    Diffeomorph.mfderivToContinuousLinearEquiv_coe]
  rfl
end PoincareMT.dSz
end
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
open scoped BigOperators ContDiff
variable {E : Type*} [Qk E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem toMatrix_endomorphismReaction_eq_curvatureReaction
    (e : OrthonormalBasis (Fin 3) ℝ E) (A : E →ₗ[ℝ] E) :
    LinearMap.toMatrix e.toBasis e.toBasis (bwo A) =
      Poincare.Geometry.avP.Operator.aMV
        (LinearMap.toMatrix e.toBasis e.toBasis A) := by
  rw [toMatrix_endomorphismReaction]
  simp [deb, Geometry.avP.Operator.aMV,
    ← Nat.cast_smul_eq_nsmul ℝ]
theorem yUH (c : ℝ) (A : E →ₗ[ℝ] E) :
    bwo (c • A) = c ^ 2 • bwo A := by
  simp only [bwo, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, smul_add, smul_sub]
  congr 2 <;> ring_nf
theorem yUI
    (hn : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hmem : A ∈ region hn t) :
    let X := max (-(hA.eigenvalues hn 2)) 0
    0 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤
      2 * LinearMap.trace ℝ E A := by
  intro X hX
  obtain ⟨_, hmem⟩ := hmem
  have htrace := hA.trace_eq_sum_eigenvalues hn
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    RCLike.ofReal_real_eq_id, id_eq] at htrace
  have h := PoincareMT.yUJ ht
    (hA.eigenvalues_antitone hn (by decide : (0 : Fin 3) ≤ 1))
    (hA.eigenvalues_antitone hn (by decide : (1 : Fin 3) ≤ 2))
    (by simpa only [htrace, add_assoc] using hmem) hX
  simpa only [X, htrace, add_assoc] using h
theorem mcq :
    ContDiff ℝ ∞ (fun A : E →L[ℝ] E =>
      (bwo A.toLinearMap).toContinuousLinearMap) := by
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ E).comp
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).symm.toLinearMap
      ).toContinuousLinearMap
  have htr : ContDiff ℝ ∞ tr := tr.contDiff
  have hsq : ContDiff ℝ ∞ (fun A : E →L[ℝ] E => A * A) := contDiff_id.mul contDiff_id
  convert ((hsq.const_smul (4 : ℝ)).sub
    (((contDiff_const (c := (2 : ℝ))).mul htr).smul contDiff_id)).add
    ((htr.pow 2 |>.sub (htr.comp hsq)).smul
      (contDiff_const (c := (1 : E →L[ℝ] E)))) using 1
  ext A v
  simp [bwo, tr, ← Nat.cast_smul_eq_nsmul ℝ]
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem gww (D : aO g)
    (x : M) (u : Qb (𝓡 n) x) :
    ∃ (U : Set M) (X : (y : M) → Qb (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U ∧
      X x = u ∧ D.connection X x = 0 := by
  classical
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let c := extChartAt (𝓡 n) x
  let U := e.baseSet ∩ c.source
  have hU : IsOpen U := e.open_baseSet.inter (isOpen_extChartAt_source x)
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hxc : x ∈ c.source := mem_extChartAt_source x
  have hx : x ∈ U := ⟨hxe, hxc⟩
  let V := FiberBundle.extend E u
  have hV : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% V) U :=
    (avC u).mono inter_subset_left
  let L : Qb (𝓡 n) x →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) c x
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt hxc
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A : E →L[ℝ] E := (e.continuousLinearMapAt ℝ x).comp
    ((D.connection V x).comp L.inverse)
  let C (i : Fin n) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap.comp A
  let φ (i : Fin n) : M → ℝ := fun y ↦ C i (c y - c x)
  let S (i : Fin n) := FiberBundle.extend E (e.symmL ℝ x (b i))
  have hS (i : Fin n) : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (S i)) U :=
    (avC (e.symmL ℝ x (b i))).mono inter_subset_left
  have hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c U := by
    apply ContMDiffOn.mono (t := U) ?_ inter_subset_right
    simpa only [c, extChartAt_source] using!
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := x) (n := ∞))
  have hφ (i : Fin n) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i) U :=
    (C i).contMDiff.comp_contMDiffOn (hc.sub contMDiffOn_const)
  have crm (i : Fin n) : φ i x = 0 := by simp [φ]
  have hcD : Qi (𝓡 n) 𝓘(ℝ, E) c x :=
    (hc.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφD (i : Fin n) : mvfderiv (𝓡 n) (φ i) x = (C i).comp L := by
    have he : φ i = (fun y ↦ C i (c y)) - (fun _ ↦ C i (c x)) := by
      funext y
      exact map_sub (C i) (c y) (c x)
    have hd : Qi (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ C i (c y)) x :=
      (C i).differentiableAt.mdifferentiableAt.comp x hcD
    ext a
    rw [he, mvfderiv_sub hd mdifferentiableAt_const, mvfderiv_const, sub_zero]
    change mvfderiv (𝓡 n) ((C i) ∘ c) x a = _
    rw [mvfderiv_comp_apply x (C i).differentiableAt.mdifferentiableAt hcD a]
    simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, L] using!
      congrArg (fun K : E →L[ℝ] ℝ ↦ K (L a)) ((C i).fderiv (x := c x))
  have hterm (i : Fin n) : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (fun y ↦ φ i y • S i y)) U := (hφ i).smul_section (hS i)
  have esl (s : Finset (Fin n)) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ ∑ i ∈ s, φ i y • S i y)) U :=
    ContMDiffOn.sum_section (fun i _ ↦ hterm i)
  have uYS (i : Fin n) :
      D.connection (fun y ↦ φ i y • S i y) x =
        (mvfderiv (𝓡 n) (φ i) x).smulRight (S i x) := by
    have hSi := ((hS i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hφi := ((hφ i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    change D.connection (φ i • S i) x = _
    rw [D.connection.isCovariantDerivativeOnUniv.leibniz hSi hφi, crm]
    simp only [zero_smul, zero_add]
  have dPq (s : Finset (Fin n)) :
      D.connection (fun y ↦ ∑ i ∈ s, φ i y • S i y) x =
        ∑ i ∈ s, D.connection (fun y ↦ φ i y • S i y) x := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using! D.connection.isCovariantDerivativeOnUniv.zero (x := x)
    | @insert i s his ih =>
      have he : (fun y ↦ ∑ j ∈ insert i s, φ j y • S j y) =
          (fun y ↦ φ i y • S i y) + (fun y ↦ ∑ j ∈ s, φ j y • S j y) := by
        funext y
        simp only [Finset.sum_insert his, Pi.add_apply]
      have hiD := ((hterm i).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      have hsD := ((esl s).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [he, D.connection.isCovariantDerivativeOnUniv.add hiD hsD, ih,
        Finset.sum_insert his]
  let W := fun y ↦ ∑ i, φ i y • S i y
  have hW := esl Finset.univ
  have hWx : W x = 0 := by simp only [W, crm, zero_smul, Finset.sum_const_zero]
  have hWD : D.connection W x = D.connection V x := by
    ext a
    have hs := congrArg (fun K : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x ↦ K a)
      (dPq Finset.univ)
    change D.connection W x a = _ at hs
    rw [hs]
    simp only [sum_apply, uYS, ContinuousLinearMap.smulRight_apply, hφD,
      ContinuousLinearMap.comp_apply]
    have jU (i : Fin n) : C i (L a) =
        b.coord i (e.continuousLinearMapAt ℝ x (D.connection V x a)) := by
      change b.coord i (e.continuousLinearMapAt ℝ x
        (D.connection V x (L.inverse (L a)))) = _
      rw [show L.inverse (L a) = a from hL.inverse_apply_eq.mpr rfl]
    simp only [jU, S, FiberBundle.extend_apply_self]
    simp only [← map_smul]
    rw [← map_sum]
    change e.symmL ℝ x (∑ i, b.repr (e.continuousLinearMapAt ℝ x
      (D.connection V x a)) i • b i) = _
    rw [b.sum_repr, e.symmL_continuousLinearMapAt hxe]
  let X := V + (-1 : ℝ) • W
  have hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% X) U :=
    hV.add_section (hW.const_smul_section (a := (-1 : ℝ)))
  refine ⟨U, X, hU, hx, hX, ?_, ?_⟩
  · simp only [X, Pi.add_apply, Pi.smul_apply, hWx, smul_zero, add_zero, V,
      FiberBundle.extend_apply_self]
  · have hVD := (hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have uYT := ((hW.const_smul_section (a := (-1 : ℝ))).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have uYU := (hW.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    change D.connection (V + (-1 : ℝ) • W) x = 0
    rw [D.connection.isCovariantDerivativeOnUniv.add hVD uYT,
      D.connection.isCovariantDerivativeOnUniv.smul_const (-1) uYU, hWD]
    simp
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uYV (D : aO g)
    {S : r6 n M 2} (hS : vX S)
    (hsymm : ∀ (y : M) (a b : Qb (𝓡 n) y), S y ![a, b] = S y ![b, a])
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hpos : ∀ (y : M), y ∈ U → ∀ a : Qb (𝓡 n) y, 0 ≤ S y ![a, a])
    (u : Qb (𝓡 n) x) (aag : S x ![u, u] = 0) :
    0 ≤ D.agS S x ![u, u] := by
  classical
  obtain ⟨A, hA⟩ := hS.1 x
  have hu0 {y : M} (a b c : Qb (𝓡 n) y) :
      Function.update ![a, b] 0 c = ![c, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu1 {y : M} (a b c : Qb (𝓡 n) y) :
      Function.update ![a, b] 1 c = ![a, c] := by
    funext i
    fin_cases i <;> simp [Function.update]
  let B : LinearMap.BilinForm ℝ (Qb (𝓡 n) x) :=
    { toFun := fun a ↦ A.toLinearMap ![a, 0] 1
      map_add' := by
        intro a b
        ext c
        simpa only [LinearMap.add_apply, MultilinearMap.toLinearMap_apply, hu1, hu0] using
          A.map_update_add ![0, c] 0 a b
      map_smul' := by
        intro s a
        ext b
        simpa only [LinearMap.smul_apply, RingHom.id_apply,
          MultilinearMap.toLinearMap_apply, hu1, hu0] using
          A.map_update_smul ![0, b] 0 s a }
  have hB (a b : Qb (𝓡 n) x) : B a b = S x ![a, b] := by
    change A (Function.update ![a, 0] 1 b) = _
    rw [hu1]
    exact (hA _).symm
  have a8J : B.IsSymm := ⟨fun a b ↦ by simpa only [hB] using hsymm x a b⟩
  have hBu : B u = 0 := LinearMap.mem_ker.mp
    ((B.apply_apply_same_eq_zero_iff (fun a ↦ by simpa only [hB] using hpos x hx a)
      (LinearMap.BilinForm.isSymm_iff.mp a8J)).mp (by simpa only [hB] using aag))
  have oLH (a : Qb (𝓡 n) x) : S x ![u, a] = 0 := by
    rw [← hB, hBu]
    rfl
  have uYX (a : Qb (𝓡 n) x) : S x ![a, u] = 0 :=
    (hsymm x a u).trans (oLH a)
  obtain ⟨V, X, hV, hxV, hX, hXu, hDX⟩ := gww D x u
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let O := (U ∩ V) ∩ e.baseSet
  have hO : IsOpen O := (hU.inter hV).inter e.open_baseSet
  have xQ : x ∈ O := ⟨⟨hx, hxV⟩, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let Smooth (Z : (y : M) → Qb (𝓡 n) y) :=
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) O
  have hXO : Smooth X := hX.mono (fun _ hy ↦ hy.1.2)
  have hE (a : Qb (𝓡 n) x) :
      Smooth (FiberBundle.extend (Qa ℝ (Fin n)) a) :=
    (avC a).mono inter_subset_right
  have c0z {k : ℕ} {Z : (y : M) → Qb (𝓡 n) y}
      {W : Fin k → (y : M) → Qb (𝓡 n) y}
      (hZ : Smooth Z) (hW : ∀ i, Smooth (W i)) :
      ∀ i, Smooth ((Fin.cons Z W : Fin (k + 1) →
        (y : M) → Qb (𝓡 n) y) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hZ
    | succ i => exact hW i
  have eOo {Z W : (y : M) → Qb (𝓡 n) y}
      (hZ : Smooth Z) (hW : Smooth W) :
      ∀ i : Fin 2, Smooth ((![Z, W] : Fin 2 →
        (y : M) → Qb (𝓡 n) y) i) := by
    intro i
    fin_cases i
    · exact hZ
    · exact hW
  have b0Y {k : ℕ} (Z : (y : M) → Qb (𝓡 n) y)
      (W : Fin k → (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ (Fin.cons Z W : Fin (k + 1) →
        (z : M) → Qb (𝓡 n) z) i y) = Fin.cons (Z y) (fun i ↦ W i y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have ffV (Z W : (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun i ↦ (![Z, W] : Fin 2 → (z : M) → Qb (𝓡 n) z) i y) =
        ![Z y, W y] := by
    funext i
    fin_cases i <;> rfl
  have car {k : ℕ} {T : r6 n M k}
      (hT : vX T)
      {Z : (y : M) → Qb (𝓡 n) y}
      {W : Fin k → (y : M) → Qb (𝓡 n) y}
      (hZ : Smooth Z) (hW : ∀ i, Smooth (W i)) {y : M} (hy : y ∈ O) :
      mvfderiv (𝓡 n) (fun z ↦ T z (fun i ↦ W i z)) y (Z y) =
        D.j7 T y (Fin.cons (Z y) (fun i ↦ W i y)) +
          ∑ i, T y (Function.update (fun j ↦ W j y) i
            (D.connection (W i) y (Z y))) := by
    have he := bWh D hT hO (c0z hZ hW) hy
    rw [b0Y] at he
    simp only [aHm, Fin.cons_zero, Fin.cons_succ] at he
    exact sub_eq_iff_eq_add.mp he
  have hzero {k : ℕ} {T : r6 n M k}
      (hT : vX T) (v : Fin k → Qb (𝓡 n) x)
      (i : Fin k) (hi : v i = 0) : T x v = 0 := by
    obtain ⟨Q, hQ⟩ := hT.1 x
    rw [hQ]
    exact Q.map_coord_zero i hi
  let K := D.j7 S
  have hK : vX K := aBA D hS
  have oLI (a b : Qb (𝓡 n) x) : K x ![a, 0, b] = 0 :=
    hzero hK _ 1 rfl
  have oLJ (a b : Qb (𝓡 n) x) : K x ![a, b, 0] = 0 :=
    hzero hK _ 2 rfl
  have oLK (a : Qb (𝓡 n) x) : S x ![0, a] = 0 := hzero hS _ 0 rfl
  have oLL (a : Qb (𝓡 n) x) : S x ![a, 0] = 0 := hzero hS _ 1 rfl
  let f := fun y ↦ S y ![X y, X y]
  have hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f O := by
    simpa only [ffV] using hS.2 O hO ![X, X] (eOo hXO hXO)
  have hfx : f x = 0 := by simpa only [f, hXu] using aag
  have hmin : IsLocalMin f x := by
    filter_upwards [hO.mem_nhds xQ] with y hy
    change f x ≤ f y
    rw [hfx]
    exact hpos y hy.1.1 (X y)
  have g6d (a : Qb (𝓡 n) x) :
      mvfderiv (𝓡 n) f x a = K x ![a, u, u] := by
    have he := car hS (hE a) (eOo hXO hXO) xQ
    simpa only [ffV, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
      Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      show (Fin.succ 0 : Fin 2) = 1 from rfl, hu0, hu1,
      hDX, zero_apply, hXu, FiberBundle.extend_apply_self,
      oLK, oLL, add_zero, Matrix.Fin.cons_vecCons, K, f] using! he
  have kJ (a : Qb (𝓡 n) x) :
      0 ≤ D.aaC S 2 x ![a, a, u, u] := by
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) a
    have hY : Smooth Y := hE a
    let C := fun y ↦ D.connection X y (Y y)
    have hC : Smooth C := by
      intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      apply cAo g C
      intro b
      let q := trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) y
      have hyq : y ∈ O ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
      exact (b5J D (hO.inter q.open_baseSet)
        (hY.mono inter_subset_left) (hXO.mono inter_subset_left)
        ((avC b).mono inter_subset_right)).contMDiffAt
          ((hO.inter q.open_baseSet).mem_nhds hyq)
    have hCx : C x = 0 := by simp only [C, hDX, zero_apply]
    let p := fun y ↦ K y ![Y y, X y, X y]
    let q := fun y ↦ S y ![C y, X y]
    let r := fun y ↦ S y ![X y, C y]
    have hp : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ p O := by
      apply (hK.2 O hO (Fin.cons Y ![X, X]) (c0z hY (eOo hXO hXO))).congr
      intro y hy
      apply congrArg (K y)
      funext i
      fin_cases i <;> rfl
    have hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q O := by
      simpa only [ffV] using hS.2 O hO ![C, X] (eOo hC hXO)
    have hr : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ r O := by
      simpa only [ffV] using hS.2 O hO ![X, C] (eOo hXO hC)
    have fO : (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) =ᶠ[𝓝 x] (p + q + r) := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      have he := car hS hY (eOo hXO hXO) hy
      simpa only [ffV, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        show (Fin.succ 0 : Fin 2) = 1 from rfl, hu0, hu1, Matrix.Fin.cons_vecCons,
        add_zero, Pi.add_apply, add_assoc, K, C, f, p, q, r] using! he
    have hdp : mvfderiv (𝓡 n) p x (Y x) =
        D.j7 K x ![Y x, Y x, u, u] +
          K x ![D.connection Y x (Y x), u, u] := by
      have he := car hK hY (c0z hY (eOo hXO hXO)) xQ
      simp only [b0Y, ffV, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update] at he
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
        show (Fin.succ 0 : Fin 2) = 1 from rfl, hu0, hu1, Matrix.Fin.cons_vecCons,
        hDX, zero_apply, hXu, oLI, oLJ, add_zero, zero_add, p] using! he
    have hdq : mvfderiv (𝓡 n) q x (Y x) = 0 := by
      have he := car hS hY (eOo hC hXO) xQ
      simpa only [ffV, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        show (Fin.succ 0 : Fin 2) = 1 from rfl, hu0, hu1, Matrix.Fin.cons_vecCons,
        hCx, hXu, hDX, zero_apply, oLI, uYX, oLK, add_zero, zero_add, q, K] using! he
    have hdr : mvfderiv (𝓡 n) r x (Y x) = 0 := by
      have he := car hS hY (eOo hXO hC) xQ
      simpa only [ffV, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        show (Fin.succ 0 : Fin 2) = 1 from rfl, hu0, hu1, Matrix.Fin.cons_vecCons,
        hCx, hXu, hDX, zero_apply, oLJ, oLH, oLL, add_zero, zero_add, r, K] using! he
    have hpD := (hp.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp)
    have hqD := (hq.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp)
    have hrD := (hr.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp)
    have hdd : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (Y x) =
        D.j7 K x ![Y x, Y x, u, u] +
          K x ![D.connection Y x (Y x), u, u] := by
      have he : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x =
          mvfderiv (𝓡 n) (p + q + r) x := fO.mfderiv_eq
      rw [he, mvfderiv_add (hpD.add hqD) hrD, mvfderiv_add hpD hqD]
      simp only [add_apply, hdp, hdq, hdr, add_zero]
    have hh : D.k8 f x a a = D.aaC S 2 x ![a, a, u, u] := by
      change mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (Y x) -
        mvfderiv (𝓡 n) f x (D.connection Y x (Y x)) = _
      rw [hdd, g6d, add_sub_cancel_right]
      simp only [Y, FiberBundle.extend_apply_self,
        aO.aaC, K]
    rw [← hh]
    exact D.k63 (hf.contMDiffAt (hO.mem_nhds xQ)) hmin a
  exact Finset.sum_nonneg fun i _ ↦ kJ (g.orthonormalBasis x i)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT.acL
private theorem yVP {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d) :
    A i j k l ^ 2 ≤ ∑ a, ∑ b, ∑ c, ∑ e, A a b c e ^ 2 := by
  calc
    A i j k l ^ 2 ≤ ∑ e, A i j k e ^ 2 :=
      Finset.single_le_sum (f := fun e ↦ A i j k e ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
    _ ≤ ∑ c, ∑ e, A i j c e ^ 2 :=
      Finset.single_le_sum (f := fun c ↦ ∑ e, A i j c e ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ b, ∑ c, ∑ e, A i b c e ^ 2 :=
      Finset.single_le_sum (f := fun b ↦ ∑ c, ∑ e, A i b c e ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ e, A a b c e ^ 2 :=
      Finset.single_le_sum (f := fun a ↦ ∑ b, ∑ c, ∑ e, A a b c e ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem scalarCurvature_abs_le_tensorNorm {g : RiemannianMetric n M}
    (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * D.iQ x := by
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let A : Fin d → Fin d → Fin d → Fin d → ℝ :=
    fun i j k l ↦ D.jW x (b i) (b j) (b k) (b l)
  have hdim : d = n := finrank_euclideanSpace_fin
  have hcomp (i j : Fin d) : |A i j i j| ≤ D.iQ x := by
    have h := Real.sqrt_le_sqrt (yVP A i j i j)
    rw [Real.sqrt_sq_eq_abs] at h
    exact h
  change |∑ i, ∑ j, A i j i j| ≤ _
  calc
    |∑ i, ∑ j, A i j i j| ≤ ∑ i, ∑ j, |A i j i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, D.iQ x :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcomp i j
    _ = (n : ℝ) ^ 2 * D.iQ x := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
noncomputable def f1k {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (τ : ℝ) : ℝ :=
  Real.sqrt τ * (F.connection (T - τ)).aF (γ τ)
noncomputable def eyY {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (τ : ℝ) : ℝ :=
  Real.sqrt τ * (F.metric (T - τ)).inner (γ τ)
    (jV (n := n) γ τ) (jV (n := n) γ τ)
theorem yVQ {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (τ : ℝ) : 0 ≤ eyY F T γ τ := by
  apply mul_nonneg (Real.sqrt_nonneg τ)
  by_cases hv : jV (n := n) γ τ = 0
  · simp [hv]
  · exact ((F.metric (T - τ)).pos (γ τ) _ hv).le
theorem qbf {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M) (τ : ℝ) :
    aBX F T γ τ =
      f1k F T γ τ + eyY F T γ τ := by
  exact mul_add _ _ _
theorem yVR {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂) :
    Qj (f1k F T p.curve) (Set.Icc τ₁ τ₂) := by
  have hscalar := (jo.azp n M J F).continuousOn.comp
    ((continuous_const.sub continuous_id).continuousOn.prodMk p.continuous)
    (fun τ hτ ↦ ⟨p.agF τ hτ, Set.mem_univ _⟩)
  exact Real.continuous_sqrt.continuousOn.mul hscalar
theorem qbg {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂) :
    IntervalIntegrable (f1k F T p.curve) MeasureTheory.volume τ₁ τ₂ := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le p.ordered.le] using yVR jo p
theorem qbd {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂) :
    IntervalIntegrable (eyY F T p.curve) MeasureTheory.volume τ₁ τ₂ := by
  have h := p.a1G.sub (qbg jo p)
  convert h using 1
  funext τ
  rw [qbf]
  ring
theorem yVS {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ K : ℝ} (p : adA F T τ₁ τ₂)
    (hτ₂ : τ₂ ≤ iE)
    (hbound : ∀ t ∈ Set.Icc (T - iE) T, ∀ x : M,
      |(F.connection t).iQ x| ≤ K)
    {τ : ℝ} (hτ : τ ∈ Set.Icc τ₁ τ₂) :
    |f1k F T p.curve τ| ≤ Real.sqrt τ₂ * (n : ℝ) ^ 2 * K := by
  have hscalar : |(F.connection (T - τ)).aF (p.curve τ)| ≤
      (n : ℝ) ^ 2 * K :=
    (scalarCurvature_abs_le_tensorNorm _ _).trans
      (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans
          (hbound _ (gL7 p.nonnegative hτ₂ hτ) _)) (sq_nonneg _))
  rw [f1k, abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]
  calc
    Real.sqrt τ * |(F.connection (T - τ)).aF (p.curve τ)| ≤
        Real.sqrt τ₂ * |(F.connection (T - τ)).aF (p.curve τ)| :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ.2) (abs_nonneg _)
    _ ≤ Real.sqrt τ₂ * ((n : ℝ) ^ 2 * K) :=
      mul_le_mul_of_nonneg_left hscalar (Real.sqrt_nonneg _)
    _ = _ := by ring
theorem qbe {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ K : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂) (hτ₂ : τ₂ ≤ iE)
    (hbound : ∀ t ∈ Set.Icc (T - iE) T, ∀ x : M,
      |(F.connection t).iQ x| ≤ K) :
    let C := Real.sqrt τ₂ * (n : ℝ) ^ 2 * K;
    -C * (τ₂ - τ₁) ≤ ag4 F T τ₁ τ₂ p.curve ∧
      (∫ τ in τ₁..τ₂, eyY F T p.curve τ) ≤
        ag4 F T τ₁ τ₂ p.curve + C * (τ₂ - τ₁) := by
  dsimp only
  let C := Real.sqrt τ₂ * (n : ℝ) ^ 2 * K
  have hp := qbg jo p
  have hk := qbd jo p
  have heq : ag4 F T τ₁ τ₂ p.curve =
      (∫ τ in τ₁..τ₂, f1k F T p.curve τ) +
      (∫ τ in τ₁..τ₂, eyY F T p.curve τ) := by
    unfold ag4
    simp_rw [qbf]
    exact intervalIntegral.integral_add hp hk
  have aQh : -C * (τ₂ - τ₁) ≤
      ∫ τ in τ₁..τ₂, f1k F T p.curve τ := by
    have h := intervalIntegral.integral_mono_on p.ordered.le
      (intervalIntegrable_const (c := -C)) hp
      (fun τ hτ ↦ (abs_le.mp (yVS p hτ₂ hbound hτ)).1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have aOh : 0 ≤ ∫ τ in τ₁..τ₂, eyY F T p.curve τ :=
    intervalIntegral.integral_nonneg p.ordered.le (fun τ _ ↦ yVQ F T _ τ)
  constructor <;> change _ ≤ _ <;> linarith
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.acL
variable {ι : Type v}
def aJP (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then ρ i ⟨s, hs⟩ else 0
@[simp]
theorem eXj (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : I) :
    aJP I ρ i s = ρ i s := by
  simp only [aJP, dif_pos s.property]
theorem gMi (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : I) :
    Qq ℝ ∞ (aJP I ρ i) (s : ℝ) := by
  apply ContMDiffAt.contDiffAt
  apply (contMDiffAt_subtype_iff (U := I) (x := s)).mp
  have heq : (fun t : I ↦ aJP I ρ i (t : ℝ)) = fun t ↦ ρ i t := by
    funext t
    exact eXj I ρ i t
  rw [heq]
  exact (ρ i).contMDiff.contMDiffAt
theorem ey1 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) :
    ∀ᶠ t : ℝ in 𝓝 (s : ℝ), ∀ i, aJP I ρ i t ≠ 0 →
      i ∈ ρ.fintsupport s := by
  have hrel : ∀ᶠ t : I in 𝓝 s, ∀ i, aJP I ρ i (t : ℝ) ≠ 0 →
      i ∈ ρ.fintsupport s := by
    filter_upwards [ρ.eventually_finsupport_subset s] with t ht
    intro i hi
    apply ht
    apply (ρ.mem_finsupport t).mpr
    simpa only [eXj, Function.mem_support] using hi
  have hw := (eventually_nhds_subtype_iff (I : Set ℝ) s
    (fun t ↦ ∀ i, aJP I ρ i t ≠ 0 → i ∈ ρ.fintsupport s)).mp hrel
  simpa only [nhdsWithin_eq_nhds.mpr (I.isOpen.mem_nhds s.property)] using hw
theorem f1o (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) {S : Finset ι}
    (hS : ∀ i, aJP I ρ i (s : ℝ) ≠ 0 → i ∈ S) :
    ∑ i ∈ S, aJP I ρ i (s : ℝ) = 1 := by
  have hsub : ρ.finsupport s ⊆ S := by
    intro i hi
    apply hS
    simpa only [eXj, Function.mem_support] using
      (ρ.mem_finsupport s).mp hi
  simpa only [eXj] using ρ.sum_finsupport' s (mem_univ s) hsub
theorem yWW (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) :
    (fun t : ℝ ↦ ∑ i ∈ ρ.fintsupport s, aJP I ρ i t) =ᶠ[𝓝 (s : ℝ)]
      fun _ ↦ (1 : ℝ) := by
  filter_upwards [I.isOpen.mem_nhds s.property,
    ey1 I ρ s] with t ht hsub
  exact f1o I ρ ⟨t, ht⟩ hsub
theorem yWX (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) :
    ∑ i ∈ ρ.fintsupport s, deriv (aJP I ρ i) (s : ℝ) = 0 := by
  have hd := HasDerivAt.fun_sum (u := ρ.fintsupport s) (fun i _ ↦
    ((gMi I ρ i s).differentiableAt (by norm_num)).hasDerivAt)
  exact hd.unique ((hasDerivAt_const (s : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (yWW I ρ s))
variable {M : Type u} [Qc M]
def eXk (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) : Set (I × M) :=
  (⋃ i, Prod.fst ⁻¹' tsupport (ρ i) ∩
    (fun z : I × M ↦ ((z.1 : ℝ), z.2)) ⁻¹' (D i)ᶜ)ᶜ
omit [Qc M] in
theorem gMj (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) {z : I × M} :
    z ∈ eXk I ρ D ↔
      ∀ i, z.1 ∈ tsupport (ρ i) → ((z.1 : ℝ), z.2) ∈ D i := by
  simp only [eXk, mem_compl_iff, mem_iUnion, mem_inter_iff,
    mem_preimage, not_exists, not_and, not_not]
theorem miy (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (hD : ∀ i, IsOpen (D i)) :
    IsOpen (eXk I ρ D) := by
  have hinc : Ja (fun z : I × M ↦ ((z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hfinite : LocallyFinite (fun i ↦ Prod.fst ⁻¹' tsupport (ρ i) ∩
      (fun z : I × M ↦ ((z.1 : ℝ), z.2)) ⁻¹' (D i)ᶜ) :=
    ((ρ.toPartitionOfUnity.locallyFinite_tsupport).preimage_continuous continuous_fst).subset
      (fun _ ↦ inter_subset_left)
  exact (hfinite.isClosed_iUnion (fun i ↦
    ((isClosed_tsupport _).preimage continuous_fst).inter
      ((hD i).isClosed_compl.preimage hinc))).isOpen_compl
def fpR (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) : Set (ℝ × M) :=
  (fun z : I × M ↦ ((z.1 : ℝ), z.2)) '' eXk I ρ D
theorem j1Z (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (hD : ∀ i, IsOpen (D i)) :
    IsOpen (fpR I ρ D) :=
  (I.isOpen.isOpenMap_subtype_val.prodMap IsOpenMap.id) _
    (miy I ρ D hD)
omit [Qc M] in
theorem j10 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (γ : ℝ → M)
    (r7 : ∀ (s : I) i, s ∈ tsupport (ρ i) → ((s : ℝ), γ s) ∈ D i) (s : I) :
    ((s : ℝ), γ s) ∈ fpR I ρ D := by
  refine ⟨(s, γ s), ?_, rfl⟩
  exact (gMj I ρ D).mpr (r7 s)
variable {n : ℕ} [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem iEs (S : Finset ι)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x) {z : ℝ × M}
    (hA : ∀ i ∈ S, Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
        (A i w.1 w.2)) z) :
    Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
        (∑ i ∈ S, A i w.1 w.2)) z := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) z.2
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd, ?_⟩
  have hc : ∀ i ∈ S, Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (fun w : ℝ × M ↦ (e ⟨w.2, A i w.1 w.2⟩).2) z :=
    fun i hi ↦ (Bundle.contMDiffAt_totalSpace.mp (hA i hi)).2
  apply (contMDiffAt_finsetSum hc).congr_of_eventuallyEq
  have iJ : ∀ᶠ w : ℝ × M in 𝓝 z, w.2 ∈ e.baseSet :=
    continuous_snd.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with w hw
  change (e ⟨w.2, ∑ i ∈ S, A i w.1 w.2⟩).2 =
    ∑ i ∈ S, (e ⟨w.2, A i w.1 w.2⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hw, map_sum]
def deF (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x)
    (s : ℝ) (x : M) : Qb (𝓡 n) x :=
  ∑ᶠ i, aJP I ρ i s • A i s x
omit [Qf (𝓡 n) ∞ M] in
theorem f1v (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x)
    {s : ℝ} (x : M) {S : Finset ι}
    (hS : ∀ i, aJP I ρ i s ≠ 0 → i ∈ S) :
    deF I ρ A s x = ∑ i ∈ S, aJP I ρ i s • A i s x := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply hS
  intro hz
  exact hi (by simp only [hz, zero_smul])
omit [Qf (𝓡 n) ∞ M] in
theorem iEt (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x) (s : I) :
    ∀ᶠ t : ℝ in 𝓝 (s : ℝ), ∀ x : M,
      deF I ρ A t x =
        ∑ i ∈ ρ.fintsupport s, aJP I ρ i t • A i t x := by
  filter_upwards [ey1 I ρ s] with t ht
  exact fun x ↦ f1v I ρ A x ht
omit [Qf (𝓡 n) ∞ M] in
theorem j1M {α : ℝ → M} {I U : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hsI : s ∈ I) (hsU : s ∈ U) :
    acy (n := n) α I s = acy (n := n) α U s := by
  unfold acy
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hsI),
    mfderivWithin_of_mem_nhds (hU.mem_nhds hsU)]
theorem yWY {g : RiemannianMetric n M} (D : aO g)
    (S : Finset ι) (A : ι → ℝ → (x : M) → Qb (𝓡 n) x) {s : ℝ} {x : M}
    (hA : ∀ i ∈ S, Qi (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y (A i s y)) x) :
    D.connection (fun y ↦ ∑ i ∈ S, A i s y) x = ∑ i ∈ S, D.connection (A i s) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change D.connection 0 x = 0
      exact D.connection.isCovariantDerivativeOn.zero
  | @insert i S hi ih =>
      have hAi := hA i (Finset.mem_insert_self i S)
      have hAS := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
      have adi : (fun y ↦ ∑ j ∈ insert i S, A j s y) =
          (fun y ↦ A i s y) + (fun y ↦ ∑ j ∈ S, A j s y) := by
        funext y
        exact Finset.sum_insert hi
      rw [adi, D.connection.isCovariantDerivativeOn.add hAi
        (MDifferentiableAt.sum_section hAS), ih hAS, Finset.sum_insert hi]
def ey0 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i)))
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : I → ℝ) ⁻¹' U i)) :
    agB (I : Set ℝ) α (acy (n := n) α I) where
  extension := deF I ρ (fun i ↦ (E i).extension)
  domain := fpR I ρ (fun i ↦ (E i).domain)
  acq := j1Z I ρ _ (fun i ↦ (E i).acq)
  arY s hs := j10 I ρ _ α
    (fun t i ht ↦ (E i).arY t (hρ i ht)) ⟨s, hs⟩
  smooth z hz := by
    rcases hz with ⟨⟨s, x⟩, hz, rfl⟩
    have hdomain := (gMj I ρ (fun i ↦ (E i).domain)).mp hz
    have aiE : ∀ i ∈ ρ.fintsupport s,
        Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
          (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
            (aJP I ρ i w.1 • (E i).extension w.1 w.2)) ((s : ℝ), x) := by
      intro i hi
      exact fpS (E i) (f := id)
        (hdomain i ((ρ.mem_fintsupport_iff s i).mp hi)) contDiffAt_id
        (gMi I ρ i s)
    have hsum := iEs (ρ.fintsupport s)
      (fun i r y ↦ aJP I ρ i r • (E i).extension r y) aiE
    apply ContMDiffAt.contMDiffWithinAt
    apply hsum.congr_of_eventuallyEq
    have iJ : ∀ᶠ w : ℝ × M in 𝓝 ((s : ℝ), x), ∀ y : M,
        deF I ρ (fun i ↦ (E i).extension) w.1 y =
          ∑ i ∈ ρ.fintsupport s, aJP I ρ i w.1 •
            (E i).extension w.1 y :=
      (continuous_fst.continuousAt : Jc (Prod.fst : ℝ × M → ℝ)
        ((s : ℝ), x)).eventually
          (iEt I ρ (fun i ↦ (E i).extension) s)
    filter_upwards [iJ] with w hw
    exact congrArg (fun v : Qb (𝓡 n) w.2 ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2 v) (hw w.2)
  agrees τ hτ := by
    let s : I := ⟨τ, hτ⟩
    have hS := (ey1 I ρ s).self_of_nhds
    rw [f1v I ρ (fun i ↦ (E i).extension) (α τ) hS]
    calc
      (∑ i ∈ ρ.fintsupport s, aJP I ρ i τ • (E i).extension τ (α τ)) =
          ∑ i ∈ ρ.fintsupport s,
            aJP I ρ i τ • acy (n := n) α I τ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hτU : τ ∈ U i := hρ i ((ρ.mem_fintsupport_iff s i).mp hi)
        rw [(E i).agrees τ hτU,
          ← j1M I.isOpen (hU i) hτ hτU]
      _ = (∑ i ∈ ρ.fintsupport s, aJP I ρ i τ) •
          acy (n := n) α I τ := (Finset.sum_smul ..).symm
      _ = acy (n := n) α I τ := by
        rw [f1o I ρ s hS, one_smul]
theorem yWZ (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i))) (s : I) (x : M)
    (hmem : ∀ i ∈ ρ.fintsupport s, ((s : ℝ), x) ∈ (E i).domain) :
    deriv (fun r ↦ deF I ρ (fun i ↦ (E i).extension) r x) (s : ℝ) =
      ∑ i ∈ ρ.fintsupport s,
        (aJP I ρ i (s : ℝ) • deriv (fun r ↦ (E i).extension r x) (s : ℝ) +
          deriv (aJP I ρ i) (s : ℝ) • (E i).extension s x) := by
  let : Qk (Qb (𝓡 n) x) :=
    inferInstanceAs (Qk (Qa ℝ (Fin n)))
  let : Ql ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Ql ℝ (Qa ℝ (Fin n)))
  have hderiv : ∀ i ∈ ρ.fintsupport s,
      Qr (fun r ↦ aJP I ρ i r • (E i).extension r x)
        (aJP I ρ i (s : ℝ) • deriv (fun r ↦ (E i).extension r x) (s : ℝ) +
          deriv (aJP I ρ i) (s : ℝ) • (E i).extension s x) (s : ℝ) := by
    intro i hi
    have hc := ((gMi I ρ i s).differentiableAt
      (by norm_num)).hasDerivAt
    have hE := (dVR (E i) (hmem i hi)).hasDerivAt
    simpa only [Pi.smul_def'] using hc.smul hE
  have iJ : (fun r ↦ deF I ρ (fun i ↦ (E i).extension) r x) =ᶠ[𝓝 (s : ℝ)]
      fun r ↦ ∑ i ∈ ρ.fintsupport s, aJP I ρ i r • (E i).extension r x :=
    (iEt I ρ (fun i ↦ (E i).extension) s).mono
      (fun _ hr ↦ hr x)
  exact ((HasDerivAt.fun_sum hderiv).congr_of_eventuallyEq iJ).deriv
theorem yW0 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i))) (s : I) (x : M)
    (hmem : ∀ i ∈ ρ.fintsupport s, ((s : ℝ), x) ∈ (E i).domain)
    {g : RiemannianMetric n M} (D : aO g) (X : Qb (𝓡 n) x) :
    D.connection (deF I ρ (fun i ↦ (E i).extension) s) x X =
      ∑ i ∈ ρ.fintsupport s,
        aJP I ρ i (s : ℝ) • D.connection ((E i).extension s) x X := by
  have hS := (ey1 I ρ s).self_of_nhds
  have adi : deF I ρ (fun i ↦ (E i).extension) s =
      fun y ↦ ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) • (E i).extension s y := by
    funext y
    exact f1v I ρ (fun i ↦ (E i).extension) y hS
  have oD : ∀ i ∈ ρ.fintsupport s,
      Qi (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y ((E i).extension s y)) x :=
    fun i hi ↦ (deA (E i) (hmem i hi)).mdifferentiableAt
      (by norm_num)
  have abK : ∀ i ∈ ρ.fintsupport s,
      Qi (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
          (aJP I ρ i (s : ℝ) • (E i).extension s y)) x :=
    fun i hi ↦ (oD i hi).smul_const_section
  rw [adi, yWY D (ρ.fintsupport s)
    (fun i r y ↦ aJP I ρ i r • (E i).extension r y) abK]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hc := D.connection.isCovariantDerivativeOn.smul_const
    (aJP I ρ i (s : ℝ)) (oD i hi)
  exact congrArg (fun L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x ↦ L X) hc
theorem qbw {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i)))
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : I → ℝ) ⁻¹' U i)) (s : I) :
    ajM F time α (acy (n := n) α I) I
        (ey0 I ρ U hU α E hρ) s =
      ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) •
        ajM F time α (acy (n := n) α (U i))
          (U i) (E i) s := by
  have hlocal : ∀ i ∈ ρ.fintsupport s, (s : ℝ) ∈ U i :=
    fun i hi ↦ hρ i ((ρ.mem_fintsupport_iff s i).mp hi)
  have hmem := fun i hi ↦ (E i).arY s (hlocal i hi)
  have aev : ∀ i ∈ ρ.fintsupport s,
      acy (n := n) α (U i) s = acy (n := n) α I s :=
    fun i hi ↦ (j1M I.isOpen (hU i) s.property (hlocal i hi)).symm
  have aFy : ∀ i ∈ ρ.fintsupport s,
      (E i).extension s (α s) = acy (n := n) α I s :=
    fun i hi ↦ ((E i).agrees s (hlocal i hi)).trans (aev i hi)
  have hcancel : (∑ i ∈ ρ.fintsupport s,
      deriv (aJP I ρ i) (s : ℝ) • (E i).extension s (α s)) = 0 := by
    calc
      _ = ∑ i ∈ ρ.fintsupport s, deriv (aJP I ρ i) (s : ℝ) •
          acy (n := n) α I s :=
        Finset.sum_congr rfl (fun i hi ↦ congrArg
          (fun v ↦ deriv (aJP I ρ i) (s : ℝ) • v) (aFy i hi))
      _ = (∑ i ∈ ρ.fintsupport s, deriv (aJP I ρ i) (s : ℝ)) •
          acy (n := n) α I s := (Finset.sum_smul ..).symm
      _ = 0 := by rw [yWX, zero_smul]
  simp only [ajM, ey0]
  rw [yWZ I ρ U α E s (α s) hmem,
    yW0 I ρ U α E s (α s) hmem,
    Finset.sum_add_distrib, hcancel, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [aev i hi, smul_add]
theorem yW1 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i)))
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : I → ℝ) ⁻¹' U i))
    (heq : ∀ i r, r ∈ U i → aTN F T α (U i) (E i) r)
    (s : I) : aTN F T α I
      (ey0 I ρ U hU α E hρ) s := by
  intro W
  let G := (F.metric (T - (s : ℝ) ^ 2)).inner (α s)
  let V (i : ι) := ajM F (fun r ↦ T - r ^ 2) α
    (acy (n := n) α (U i)) (U i) (E i) s
  let R := cJL F (fun r ↦ T - r ^ 2) α s W
  let C := 4 * (s : ℝ) * (F.connection (T - (s : ℝ) ^ 2)).e4 (α s)
    (acy (n := n) α I s) W
  let B := 2 * (s : ℝ) ^ 2 * R - C
  have hS := (ey1 I ρ s).self_of_nhds
  have mhR : ∀ i ∈ ρ.fintsupport s, G (V i) W = B := by
    intro i hi
    have hsU : (s : ℝ) ∈ U i := hρ i ((ρ.mem_fintsupport_iff s i).mp hi)
    have h := heq i s hsU W
    unfold aUN at h
    rw [← j1M I.isOpen (hU i) s.property hsU] at h
    change G (V i) W - 2 * (s : ℝ) ^ 2 * R + C = 0 at h
    dsimp only [B]
    linarith
  have d7 : G (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) • V i) W =
      ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * G (V i) W := by
    rw [map_sum]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [G.map_smul]
    rfl
  have hinner : G (ajM F (fun r ↦ T - r ^ 2) α
      (acy (n := n) α I) I
      (ey0 I ρ U hU α E hρ) s) W = B := by
    rw [qbw F (fun r ↦ T - r ^ 2) I ρ U hU α E hρ s]
    change G (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) • V i) W = B
    rw [d7]
    calc
      (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * G (V i) W) =
          ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * B :=
        Finset.sum_congr rfl (fun i hi ↦ congrArg
          (fun r ↦ aJP I ρ i (s : ℝ) * r) (mhR i hi))
      _ = (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ)) * B :=
        (Finset.sum_mul ..).symm
      _ = B := by rw [f1o I ρ s hS, one_mul]
  change G (ajM F (fun r ↦ T - r ^ 2) α
      (acy (n := n) α I) I
      (ey0 I ρ U hU α E hρ) s) W - 2 * (s : ℝ) ^ 2 * R + C = 0
  rw [hinner]
  dsimp only [B]
  ring
theorem qbn {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {I : Set ℝ} (hI : IsOpen I) (α : ℝ → M)
    (hloc : ∀ s ∈ I, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ⊆ I ∧
      ∃ E : agB U α (acy (n := n) α U),
        ∀ r ∈ U, aTN F T α U E r) :
    ∃ E : agB I α (acy (n := n) α I),
      ∀ s ∈ I, aTN F T α I E s := by
  classical
  let O : TopologicalSpace.Opens ℝ := ⟨I, hI⟩
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  choose U hU hsU _hsub E heq using fun s : O ↦ hloc s s.property
  have hcover : (univ : Set O) ⊆ ⋃ i : O, (Subtype.val : O → ℝ) ⁻¹' U i := by
    intro s _
    exact mem_iUnion.mpr ⟨s, hsU s⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SmoothPartitionOfUnity O (𝓘(ℝ, ℝ)) O univ,
      ρ.IsSubordinate (fun i ↦ (Subtype.val : O → ℝ) ⁻¹' U i) :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ)) isClosed_univ _
      (fun i ↦ (hU i).preimage continuous_subtype_val) hcover
  refine ⟨ey0 O ρ U hU α E hρ, ?_⟩
  intro s hs
  exact yW1 F T O ρ U hU α E hρ heq ⟨s, hs⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
def iEu {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))) :
    agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))) where
  extension s y := (2 * s) • E.extension (s ^ 2) y
  domain := {z : ℝ × M | (z.1 ^ 2, z.2) ∈ E.domain}
  acq := by
    apply E.acq.preimage
    fun_prop
  arY s hs := E.arY _ (b2E p.nonnegative hs).2
  smooth z hz := by
    apply ContMDiffAt.contMDiffWithinAt
    exact fpS E
      (f := fun s ↦ s ^ 2) (c := fun s ↦ 2 * s) hz
      (contDiffAt_id.pow 2) (contDiffAt_const.mul contDiffAt_id)
  agrees s hs := by
    change (2 * s) • E.extension (s ^ 2) (p.curve (s ^ 2)) = _
    rw [E.agrees _ (b2E p.nonnegative hs).2,
      f1w p hs]
theorem yW6 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    deriv (fun r ↦ (iEu p E).extension r (p.curve (s ^ 2))) s =
      (4 * s ^ 2) • deriv (fun r ↦ E.extension r (p.curve (s ^ 2))) (s ^ 2) +
        (2 : ℝ) • acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2) := by
  let : Qk (Qb (𝓡 n) (p.curve (s ^ 2))) :=
    inferInstanceAs (Qk (Qa ℝ (Fin n)))
  let : Ql ℝ (Qb (𝓡 n) (p.curve (s ^ 2))) :=
    inferInstanceAs (Ql ℝ (Qa ℝ (Fin n)))
  have hτ := (b2E p.nonnegative hs).2
  have htime := (dVR E (E.arY _ hτ)).hasDerivAt
  have hsq : Qr (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have jg : Qr (fun r : ℝ ↦ 2 * r) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  have hd := (jg.smul (htime.scomp s (h := fun r : ℝ ↦ r ^ 2) hsq)).deriv
  change deriv (fun r ↦ (2 * r) • E.extension (r ^ 2) (p.curve (s ^ 2))) s = _
  simpa only [Pi.smul_def', Function.comp_def, E.agrees _ hτ, smul_smul,
    show 2 * s * (2 * s) = 4 * s ^ 2 by ring] using hd
theorem yW7 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    (F.connection (T - s ^ 2)).connection
        ((iEu p E).extension s) (p.curve (s ^ 2))
        (acy (n := n) (aB2 p.curve)
          (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) s) =
      (4 * s ^ 2) • (F.connection (T - s ^ 2)).connection (E.extension (s ^ 2))
        (p.curve (s ^ 2))
        (acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2)) := by
  have hτ := (b2E p.nonnegative hs).2
  have oD := (deA E (E.arY _ hτ)).mdifferentiableAt
    (by norm_num)
  have hcov := (F.connection (T - s ^ 2)).connection.isCovariantDerivativeOn.smul_const
    (2 * s) oD
  change (F.connection (T - s ^ 2)).connection ((2 * s) • E.extension (s ^ 2))
    (p.curve (s ^ 2)) _ = _
  rw [hcov, f1w p hs]
  simp only [smul_apply, map_smul, smul_smul,
    show 2 * s * (2 * s) = 4 * s ^ 2 by ring]
theorem yW8 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    ajM F (fun r ↦ T - r ^ 2)
        (aB2 p.curve)
        (acy (n := n) (aB2 p.curve)
          (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (iEu p E) s =
      (2 : ℝ) • acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2) +
        (4 * s ^ 2) • ajM F (fun r ↦ T - r) p.curve
          (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))
          (Set.Ioo τ₁ τ₂) E (s ^ 2) := by
  simp only [ajM, aB2, smul_add]
  rw [yW6 p E hs, yW7 p E hs]
  abel
theorem yW9 (jo : kD.{u})
    {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (W : Qb (𝓡 n) (p.curve (s ^ 2))) :
    aUN F T (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (iEu p E) s W =
      (4 * s ^ 2) * f1i F T p.curve (Set.Ioo τ₁ τ₂) E (s ^ 2) W := by
  have hs0 := (b2E p.nonnegative hs).1.ne'
  let G := (F.metric (T - s ^ 2)).inner (p.curve (s ^ 2))
  let X := acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2)
  let A := ajM F (fun r ↦ T - r) p.curve
    (acy (n := n) p.curve (Set.Ioo τ₁ τ₂)) (Set.Ioo τ₁ τ₂) E (s ^ 2)
  have d7 : G ((2 : ℝ) • X + (4 * s ^ 2) • A) W =
      2 * G X W + (4 * s ^ 2) * G A W := by
    rw [G.map_add, G.map_smul, G.map_smul]
    rfl
  unfold aUN f1i
  rw [yW8 p E hs, f1w p hs]
  rw [j11 jo]
  unfold cJL aB2
  rw [d7]
  field_simp [hs0]
  ring
theorem yWq {J : Set ℝ}
    {F : bY n M J} {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂) (hp : ccp F T τ₁ τ₂ p) :
    ∃ E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))),
      ∀ s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
        aTN F T (aB2 p.curve)
          (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) E s := by
  obtain ⟨E, hE⟩ := hp
  refine ⟨iEu p E, ?_⟩
  intro s hs W
  rw [yW9 jo p E hs W,
    hE _ (b2E p.nonnegative hs).2 W, mul_zero]
end PoincareMT.acL
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
def eQE {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) {u : ℝ} (hu : u ∈ V.afZ) :
    adA F T τ₁ τ₂ := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (Real.sqrt τ, u))
      (Set.Icc τ₁ τ₂) V.awH := by
    intro τ hτ
    exact V.aA2
      ⟨⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩, hu⟩
  have aFy (τ : ℝ) (hτ : τ ∈ Set.Icc τ₁ τ₂) :
      V.wJ (Real.sqrt τ) u = V.family τ u := by
    have hnonneg : 0 ≤ τ := p.nonnegative.trans hτ.1
    simpa only [Real.sq_sqrt hnonneg] using V.azL (Real.sqrt τ)
      ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩ u hu
  refine {
    curve := fun τ ↦ V.family τ u
    nonnegative := p.nonnegative
    ordered := p.ordered
    bhj := p.bhj
    agF := p.agF
    continuous := ?_
    regular := ?_
    a1G := V.a1G u hu }
  · exact (V.azM.continuousOn.comp
      (Real.continuous_sqrt.prodMk continuous_const).continuousOn hmaps).congr
        (fun τ hτ ↦ (aFy τ hτ).symm)
  · have yT : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt
        (Set.Ioo τ₁ τ₂) := by
      intro τ hτ
      exact (Real.contDiffAt_sqrt
        (ne_of_gt (lt_of_le_of_lt p.nonnegative hτ.1))).contMDiffAt.contMDiffWithinAt
    exact ((V.azM.of_le (by simp)).comp
      (yT.prodMk contMDiffOn_const) (hmaps.mono_left Set.Ioo_subset_Icc_self)).congr
        (fun τ hτ ↦ (aFy τ (Set.Ioo_subset_Icc_self hτ)).symm)
theorem yWI {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (hmin : aEx F T τ₁ τ₂ p)
    (V : dey F T τ₁ τ₂ p) :
    IsLocalMin (brw V.toaqx) 0 := by
  have hzero : brw V.toaqx 0 = ag4 F T τ₁ τ₂ p.curve := by
    have aak : (fun τ ↦ V.family τ 0) = p.curve := funext V.at_zero
    simp only [brw, aak]
  change ∀ᶠ u in 𝓝 (0 : ℝ),
    brw V.toaqx 0 ≤ brw V.toaqx u
  refine Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩) ?_
  intro u hu
  rw [hzero]
  exact hmin (eQE V.toaqx hu) (V.cPC u hu) (V.gqv u hu)
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {E : Type v} [Qk E] [Ql ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem y9h {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u}) (T : ℝ)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qd (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (mo : ∀ z ∈ U, 0 < z.2) (htime : ∀ z ∈ U, T - z.2 ∈ J) :
    Qu ℝ ∞ (fun z : E × ℝ ↦
      aBX F T (fun s ↦ f (z.1, s)) z.2) U := by
  have hbase : Qd (𝓘(ℝ, E × ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : E × ℝ ↦ (T - z.2, f z)) U :=
    (contDiff_const.sub contDiff_snd).contMDiff.contMDiffOn.prodMk hf
  have hg := F.smooth.comp hbase (fun z hz ↦ ⟨htime z hz, Set.mem_univ _⟩)
  have zW := fd6 f U hU hf
  have heval : Qd (𝓘(ℝ, E × ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : E × ℝ ↦
        (⟨f z, (F.metric (T - z.2)).inner (f z)
          (jV (n := n) (fun s ↦ f (z.1, s)) z.2)
          (jV (n := n) (fun s ↦ f (z.1, s)) z.2)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) U :=
    hg.clm_bundle_apply₂ zW zW
  have zQ : Qd (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z : E × ℝ ↦ (F.metric (T - z.2)).inner (f z)
        (jV (n := n) (fun s ↦ f (z.1, s)) z.2)
        (jV (n := n) (fun s ↦ f (z.1, s)) z.2)) U := by
    intro z hz
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval z hz)).2
  have hscalar := ((jo.azp n M J F).comp hbase
    (fun z hz ↦ ⟨htime z hz, Set.mem_univ _⟩)).contDiffOn
  have yT : Qu ℝ ∞ (fun z : E × ℝ ↦ Real.sqrt z.2) U :=
    contDiff_snd.contDiffOn.sqrt (fun z hz ↦ (mo z hz).ne')
  exact yT.mul (hscalar.add zQ.contDiffOn)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle BigOperators RealInnerProductSpace
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem lVJ (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    (X : Qb (𝓡 n) p) :
    |mvfderiv (𝓡 n) D.aF p X| ≤
      (n : ℝ) ^ 2 * D.aah 1 p * g.cV p X := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis p
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) p))) :
      g.cV p (b i) = 1 := by
    change Real.sqrt ⟪b i, b i⟫ = 1
    rw [← norm_eq_sqrt_real_inner, b.norm_eq_one]
  have aJ9 := jo.acO n M g D
  have hDR := aJ9.2.2.1 4 D.wX aJ9.1
  have hterm (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) p))) :
      |D.j7 D.wX p ![X, b i, b j, b i, b j]| ≤
        D.aah 1 p * g.cV p X := by
    have h := qgi g (D.j7 D.wX)
      hDR p ![X, b i, b j, b i, b j]
    simpa [aO.aah,
      aO.aaC, Fin.prod_univ_succ, hb] using h
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  rw [qgj jo D]
  calc
    _ ≤ ∑ i, |∑ j, D.j7 D.wX p
        ![X, b i, b j, b i, b j]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D.j7 D.wX p
        ![X, b i, b j, b i, b j]| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) p)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 n) p)),
          D.aah 1 p * g.cV p X :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = _ := by simp [hdim, pow_two, mul_assoc]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qeM {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE b : ℝ)
    (hb : 0 < b) (hmax : b < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (α : ℝ → M) (s : ℝ) (hs : s ∈ Set.Ioo 0 (Real.sqrt b))
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    Qr (fun r ↦ (F.connection (T - r ^ 2)).aF (α r))
      (2 * s * (-((F.connection (T - s ^ 2)).laplacian
          (F.connection (T - s ^ 2)).aF (α s) +
            2 * (F.connection (T - s ^ 2)).z6 (α s))) +
        mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF (α s)
          (jV α s)) s := by
  have aaJ : 0 < iE := hb.trans hmax
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans hs.1,
      hs.2.trans (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hf : Qi ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ))
      (fun z : ℝ × M ↦ (F.connection (T - z.1 ^ 2)).aF z.2) (s, α s) :=
    ((eXA F jo T iE aaJ ko).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime, Set.mem_univ (α s)⟩)).mdifferentiableAt
      (by simp)
  have hchain := gLY
    (fun z : ℝ × M ↦ (F.connection (T - z.1 ^ 2)).aF z.2) α s hf hα
  have aek : s ^ 2 ∈ Set.Icc 0 b := by
    constructor
    · exact sq_nonneg s
    · nlinarith [hs.1, hs.2, Real.sqrt_nonneg b, Real.sq_sqrt hb.le]
  have iJ : ∀ᶠ r in 𝓝 s, r ^ 2 ∈ Set.Icc 0 b := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact ⟨sq_nonneg r, by nlinarith [hr.1, hr.2, Real.sqrt_nonneg b, Real.sq_sqrt hb.le]⟩
  have y8Y : Qr (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hpartial := (mk9 (F := F) jo ko hmax.le
    aek (α s)).comp_hasDerivAt (h := fun r : ℝ ↦ r ^ 2) s y8Y iJ
  dsimp only [Function.comp_def] at hpartial hchain
  rw [hpartial.deriv] at hchain
  convert! hchain using 1 <;> ring
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y7c {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (x : M) (u v : Qb (𝓡 n) x) :
    Qr (fun r ↦ (F.metric (T - r ^ 2)).inner x u v)
      (4 * s * (F.connection (T - s ^ 2)).e4 x u v) s := by
  have lB : Qr (fun r : ℝ ↦ T - r ^ 2) (-2 * s) s := by
    simpa only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, neg_mul] using
      (hasDerivAt_pow 2 s).const_sub T
  have iJ : ∀ᶠ r in 𝓝 s, T - r ^ 2 ∈ J := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact ko (fp0 T hb hr)
  have h := (F.equation (T - s ^ 2)
    (ko (fp0 T hb hs)) x u v).comp_hasDerivAt s lB iJ
  convert! h using 1 <;> first | rfl | ring
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem dp5 {J : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (γ : ℝ → M)
    (Y : (t : ℝ) → Qb (𝓡 n) (γ t)) (I : Set ℝ)
    (E E' : agB I γ Y) (s : ℝ) (hs : s ∈ I)
    (hI : UniqueDiffWithinAt ℝ I s)
    (hγ : Qi (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    ajM F time γ Y I E s =
      ajM F time γ Y I E' s := by
  let b := (stdOrthonormalBasis ℝ V).toBasis
  let e := trivializationAt V (Qb (𝓡 n) : M → Type _) (γ s)
  have hq : γ s ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ s)
  have hE (A : agB I γ Y) :
      Qi ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
        (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' V z.2 (A.extension z.1 z.2)) (s, γ s) :=
    (A.smooth.contMDiffAt (A.acq.mem_nhds (A.arY s hs))).mdifferentiableAt
      (by simp)
  have hv : acy γ I s = jV γ s :=
    congrArg (fun L : ℝ →L[ℝ] Qb (𝓡 n) (γ s) ↦ L 1)
      (mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt hγ)
  unfold ajM
  rw [hv, qfu (F.connection (time s)) b (γ s) γ s
    E.extension hq (hE E) hγ,
    qfu (F.connection (time s)) b (γ s) γ s
      E'.extension hq (hE E') hγ]
  apply Finset.sum_congr rfl
  intro i _
  have heq : ∀ t ∈ I,
      e.localFrameCoeff (𝓡 n) b i (γ t) (E.extension t (γ t)) =
        e.localFrameCoeff (𝓡 n) b i (γ t) (E'.extension t (γ t)) := by
    intro t ht
    rw [E.agrees t ht, E'.agrees t ht]
  have hd (A : agB I γ Y) : DifferentiableAt ℝ
      (fun t ↦ e.localFrameCoeff (𝓡 n) b i (γ t) (A.extension t (γ t))) s :=
    (gLY
      (fun z : ℝ × M ↦ e.localFrameCoeff (𝓡 n) b i z.2 (A.extension z.1 z.2)) γ s
      (mj8 b (γ s) (γ s) s
        A.extension hq (hE A) i) hγ).differentiableAt
  have hder : deriv
      (fun t ↦ e.localFrameCoeff (𝓡 n) b i (γ t) (E.extension t (γ t))) s =
      deriv (fun t ↦ e.localFrameCoeff (𝓡 n) b i (γ t) (E'.extension t (γ t))) s :=
    hI.eq_deriv I
      ((hd E).hasDerivAt.hasDerivWithinAt.congr_of_mem (fun t ht ↦ (heq t ht).symm) hs)
      (hd E').hasDerivAt.hasDerivWithinAt
  exact congrArg₂ (· + ·) (congrArg (· •
    (F.connection (time s)).connection (e.localFrame b i) (γ s) (jV γ s))
      (heq s hs)) (congrArg (· • e.localFrame b i (γ s)) hder)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qgv (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) (ht : 0 < τ) (hm : τ < iE) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Function.Bijective (mfderiv ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      (fun z : Qb (𝓡 n) p × ℝ ↦ (A.gamma z.1 z.2, z.2)) (Z, τ)) ↔
      Function.Bijective (A.aGm Z τ) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hgs := A.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (Z, τ) ∈ Set.univ ×ˢ Set.Ioo 0 iE from ⟨Set.mem_univ _, ht, hm⟩))
  have hg := hgs.mdifferentiableAt (by simp)
  rw [mfderiv_prodMk hg mdifferentiableAt_snd, mfderiv_snd]
  apply jFX _ (A.aGm Z τ)
  · intro z
    rfl
  · intro W
    change mfderiv ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (𝓡 n)
      (fun z ↦ A.gamma z.1 z.2) (Z, τ) (W, 0) = A.aGm Z τ W
    rw [mfderiv_prod_eq_add_apply hg]
    simp only [map_zero, add_zero, apa.aGm]
    rfl
set_option backward.isDefEq.respectTransparency false in
theorem mk6 (A : apa F T iE p)
    (z : Qb (𝓡 n) p × ℝ) (ht : 0 < z.2) (hm : z.2 < iE)
    (hbij : Function.Bijective (A.aGm z.1 z.2)) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∃ e : Qg (Qb (𝓡 n) p × ℝ) (M × ℝ),
      z ∈ e.source ∧ e.source ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      Set.EqOn e (fun w ↦ (A.gamma w.1 w.2, w.2)) e.source ∧
      Qd ((𝓡 n).prod (𝓘(ℝ, ℝ)))
        ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) ∞ e.symm e.target ∧
      ∀ w ∈ e.source, Function.Bijective (A.aGm w.1 w.2) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  letI : Qe (Qa ℝ (Fin n) × ℝ) (M × ℝ) :=
    prodChartedSpace (Qa ℝ (Fin n)) M ℝ ℝ
  letI : Qf (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) M ℝ
  let Φ : Qb (𝓡 n) p × ℝ → M × ℝ := fun w ↦ (A.gamma w.1 w.2, w.2)
  have hf : Qd (𝓘(ℝ, Qb (𝓡 n) p × ℝ))
      (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) ∞ Φ (Set.univ ×ˢ Set.Ioo 0 iE) := by
    convert! A.bwt.prodMk contMDiffOn_snd using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have kL : Function.Bijective (mfderiv (𝓘(ℝ, Qb (𝓡 n) p × ℝ))
      (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) Φ z) := by
    convert! (qgv A z.1 z.2 ht hm).mpr hbij using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    congr 2 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  obtain ⟨e, hze, hsub, he, hinv, hderiv⟩ := fiE Φ
    (Set.univ ×ˢ Set.Ioo 0 iE) (isOpen_univ.prod isOpen_Ioo) hf z
    ⟨Set.mem_univ _, ht, hm⟩ kL
  refine ⟨e, hze, hsub, he, ?_, ?_⟩
  · convert! hinv using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  · intro w hw
    apply (qgv A w.1 w.2 (hsub hw).2.1 (hsub hw).2.2).mp
    convert! hderiv w hw using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    congr 2 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem gMH (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (s : ℝ) (hs : s ∈ Set.Ioo 0 (Real.sqrt iE)) :
    (jV (n := n) (A.wJ Z) s : Qa ℝ (Fin n)) =
      (2 * s) • jV (n := n) (A.gamma Z) (s ^ 2) := by
  have qgx : 0 < iE := Real.sqrt_pos.mp (hs.1.trans hs.2)
  have aJh : s ^ 2 < iE := by
    nlinarith [hs.1, hs.2, Real.sq_sqrt qgx.le]
  have hdiff := (mlF A Z (s ^ 2)
    (sq_pos_of_pos hs.1) aJh).mdifferentiableAt (by simp)
  have heq : A.wJ Z =ᶠ[nhds s] fun r ↦ A.gamma Z (r ^ 2) := by
    apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    intro r hr
    exact A.azL Z r ⟨hr.1.le, hr.2⟩
  exact (iDM heq).trans
    (qgl (A.gamma Z) s hdiff)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
noncomputable def cct (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (c : ℝ) (r : ℝ) : Q :=
  chartAt Q (A.wJ Z (Real.sqrt c)) (A.wJ (Z + r • W) (Real.sqrt c))
structure cKG (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (c b : ℝ) where
  family : (ℝ × Q) × ℝ → M
  domain : Set ((ℝ × Q) × ℝ)
  parameters : Set (ℝ × Q)
  aHN : IsOpen domain
  cgK : IsOpen parameters
  aCc : (0, cct A Z W c 0) ∈ parameters
  iFG : parameters ×ˢ Set.Icc 0 (Real.sqrt b) ⊆ domain
  smooth : Qd (𝓘(ℝ, (ℝ × Q) × ℝ)) (𝓡 n) ∞ family domain
  target_mem : ∀ z ∈ parameters,
    z.2 ∈ (chartAt Q (A.wJ Z (Real.sqrt c))).target
  left : ∀ r y, family ((r, y), 0) = p
  right : ∀ r y, family ((r, y), Real.sqrt b) = A.wJ (Z + r • W) (Real.sqrt b)
  marked : ∀ r y, family ((r, y), Real.sqrt c) =
    (chartAt Q (A.wJ Z (Real.sqrt c))).symm y
  recovery : ∀ z ∈ parameters, ∀ s ∈ Set.Icc 0 (Real.sqrt b),
    family ((z.1, cct A Z W c z.1), s) = A.wJ (Z + z.1 • W) s
  av5 : Qq ℝ ∞ (cct A Z W c) 0
  qfY : ∀ᶠ r in 𝓝 (0 : ℝ), (r, cct A Z W c r) ∈ parameters
set_option backward.isDefEq.respectTransparency false in
theorem y6t (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (c b : ℝ)
    (hc : 0 < c) (hcb : c < b) (hmax : b < iE) :
    Nonempty (cKG A Z W c b) := by
  let V := (bGx A Z W b (hc.trans hcb) hmax).toaqx
  let H : ℝ × ℝ → M := fun z ↦ A.wJ (Z + z.1 • W) z.2
  let U := Prod.swap ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage continuous_swap
  have hV : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hH : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H U :=
    hV.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have ahG (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.sqrt b)) : (0, s) ∈ U := by
    change (s, (0 : ℝ)) ∈ V.awH
    apply V.aA2
    exact ⟨by simpa only [abF, Real.sqrt_zero] using hs,
      neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hH0 : H (0, Real.sqrt c) = A.wJ Z (Real.sqrt c) := by
    simp only [H, zero_smul, add_zero]
  obtain ⟨Φ, Ω, N, hΩ, hN, h0N, hNΩ, hΦ, hinfo, hleft, hright, hmarked, dlS⟩ :=
    qeY H U hU hH 0 (Real.sqrt b) (Real.sqrt c)
      ⟨Real.sqrt_pos.mpr hc, Real.sqrt_lt_sqrt hc.le hcb⟩ ahG
  let e := chartAt Q (A.wJ Z (Real.sqrt c))
  let a := cct A Z W c
  have ha : Qq ℝ ∞ a 0 := by
    have hmem := ahG (Real.sqrt c)
      ⟨Real.sqrt_nonneg c, Real.sqrt_le_sqrt hcb.le⟩
    have sO : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞
        (fun r ↦ H (r, Real.sqrt c)) 0 :=
      (hH.contMDiffAt (hU.mem_nhds hmem)).comp 0
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have hsource : H (0, Real.sqrt c) ∈ e.source := by
      rw [hH0]
      exact mem_chart_source Q _
    have lC : Qh (𝓡 n) (𝓡 n) ∞ e (H (0, Real.sqrt c)) :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hsource)
    exact (lC.comp 0 sO).contDiffAt
  have hcenter : (0, a 0) ∈ N := by
    simpa only [hH0, a, cct, zero_smul, add_zero] using h0N
  have hdiag : ∀ᶠ r in 𝓝 (0 : ℝ), (r, a r) ∈ N :=
    (continuousAt_id.prodMk ha.continuousAt).preimage_mem_nhds (hN.mem_nhds hcenter)
  refine ⟨{
    family := Φ
    domain := Ω
    parameters := N
    aHN := hΩ
    cgK := hN
    aCc := hcenter
    iFG := hNΩ
    smooth := hΦ
    target_mem := ?_
    left := ?_
    right := hright
    marked := ?_
    recovery := ?_
    av5 := ha
    qfY := hdiag
  }⟩
  · intro z hz
    simpa only [hH0] using (hinfo z hz).1
  · intro r y
    exact (hleft r y).trans (A.bFX (Z + r • W))
  · intro r y
    simpa only [hH0] using hmarked r y
  · intro z hz s hs
    simpa only [hH0, H, cct] using dlS z hz s hs
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def deE {I U : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (α s)} (hsub : I ⊆ U)
    (E : agB U α Y) : agB I α Y where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := E.arY s (hsub hs)
  smooth := E.smooth
  agrees s hs := E.agrees s (hsub hs)
def qb0 {ι : Type v} (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (α : ℝ → M) (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : ∀ i, agB (U i) α Y)
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : I → ℝ) ⁻¹' U i)) :
    agB (I : Set ℝ) α Y where
  extension := deF I ρ (fun i ↦ (E i).extension)
  domain := fpR I ρ (fun i ↦ (E i).domain)
  acq := j1Z I ρ _ (fun i ↦ (E i).acq)
  arY s hs := j10 I ρ _ α
    (fun t i ht ↦ (E i).arY t (hρ i ht)) ⟨s, hs⟩
  smooth z hz := by
    rcases hz with ⟨⟨s, x⟩, hz, rfl⟩
    have hdomain := (gMj I ρ (fun i ↦ (E i).domain)).mp hz
    have aiE : ∀ i ∈ ρ.fintsupport s,
        Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
          (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
            (aJP I ρ i w.1 • (E i).extension w.1 w.2)) ((s : ℝ), x) := by
      intro i hi
      exact fpS (E i) (f := id)
        (hdomain i ((ρ.mem_fintsupport_iff s i).mp hi)) contDiffAt_id
        (gMi I ρ i s)
    have hsum := iEs (ρ.fintsupport s)
      (fun i r y ↦ aJP I ρ i r • (E i).extension r y) aiE
    apply ContMDiffAt.contMDiffWithinAt
    apply hsum.congr_of_eventuallyEq
    have iJ : ∀ᶠ w : ℝ × M in 𝓝 ((s : ℝ), x), ∀ y : M,
        deF I ρ (fun i ↦ (E i).extension) w.1 y =
          ∑ i ∈ ρ.fintsupport s, aJP I ρ i w.1 •
            (E i).extension w.1 y :=
      (continuous_fst.continuousAt : Jc (Prod.fst : ℝ × M → ℝ)
        ((s : ℝ), x)).eventually
          (iEt I ρ (fun i ↦ (E i).extension) s)
    filter_upwards [iJ] with w hw
    exact congrArg (fun v : Qb (𝓡 n) w.2 ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2 v) (hw w.2)
  agrees t ht := by
    let s : I := ⟨t, ht⟩
    have hS := (ey1 I ρ s).self_of_nhds
    rw [f1v I ρ (fun i ↦ (E i).extension) (α t) hS]
    calc
      (∑ i ∈ ρ.fintsupport s, aJP I ρ i t • (E i).extension t (α t)) =
          ∑ i ∈ ρ.fintsupport s, aJP I ρ i t • Y t := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(E i).agrees t (hρ i ((ρ.mem_fintsupport_iff s i).mp hi))]
      _ = (∑ i ∈ ρ.fintsupport s, aJP I ρ i t) • Y t :=
        (Finset.sum_smul ..).symm
      _ = Y t := by rw [f1o I ρ s hS, one_smul]
theorem qb1 {I : Set ℝ} (hI : IsOpen I)
    (α : ℝ → M) (Y : ∀ s, Qb (𝓡 n) (α s))
    (hloc : ∀ s ∈ I, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      Nonempty (agB U α Y)) :
    Nonempty (agB I α Y) := by
  classical
  let O : TopologicalSpace.Opens ℝ := ⟨I, hI⟩
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  choose U hU hsU hE using fun s : O ↦ hloc s s.property
  let E := fun s : O ↦ Classical.choice (hE s)
  have hcover : (univ : Set O) ⊆ ⋃ i : O, (Subtype.val : O → ℝ) ⁻¹' U i := by
    intro s _
    exact mem_iUnion.mpr ⟨s, hsU s⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SmoothPartitionOfUnity O (𝓘(ℝ, ℝ)) O univ,
      ρ.IsSubordinate (fun i ↦ (Subtype.val : O → ℝ) ⁻¹' U i) :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ)) isClosed_univ _
      (fun i ↦ (hU i).preimage continuous_subtype_val) hcover
  exact ⟨qb0 O ρ U α Y E hρ⟩
theorem gMf {I : Set ℝ} (hI : IsOpen I)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) I) :
    Nonempty (agB I α Y) := by
  apply qb1 hI α Y
  intro s hs
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (α s)
  let U := I ∩ α ⁻¹' e.baseSet
  have hU : IsOpen U := hα.continuousOn.isOpen_inter_preimage hI e.open_baseSet
  have hsU : s ∈ U := ⟨hs, show α s ∈ e.baseSet from
    mem_baseSet_trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (α s)⟩
  let y := fun r ↦ (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r) (Y r))).2
  have hpair := e.contMDiffOn.comp (hY.mono inter_subset_left)
    (fun r hr ↦ e.mem_source.mpr hr.2)
  have hy : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ y U := fun r hr ↦ (hpair r hr).snd
  refine ⟨U, hU, hsU, ⟨gL9 e y hU Subset.rfl
    (fun r hr ↦ hr.2) hy ?_⟩⟩
  intro r hr
  exact e.symm_apply_apply_mk hr.2 (Y r)
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alj
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T R : ℝ} {p : M}
theorem p4V
    (G : alj F T R p) {q : M} {τ : ℝ}
    (hq : (q, τ) ∈ G.cBb) :
    ∃ Z, (Z, τ) ∈ G.toapa.ahS ∧ G.gamma Z τ = q := by
  have ht := G.fQO (q, τ) hq
  have hs := G.aJi.map_target hq
  rw [G.cuh] at hs
  have yI := G.aJi.right_inv hq
  rw [G.cgM] at yI
  refine ⟨(G.aJi.symm (q, τ)).1, ?_, ?_⟩
  · have heq : ((G.aJi.symm (q, τ)).1, τ) = G.aJi.symm (q, τ) :=
      Prod.ext rfl ht.symm
    exact heq.symm ▸ hs
  · simpa only [ht] using congrArg Prod.fst yI
theorem y4I
    (G : alj F T R p) {q : M} {τ : ℝ}
    (r : aZQ F T R p q τ) :
    ∃ Z, G.gamma Z τ = q ∧ G.toapa.dCG Z τ := by
  obtain ⟨Z, hZ, _⟩ := G.fQP τ r.ai5 r.ad4
    r.path r.fiH r.minimizing
  have j6 : G.gamma Z τ = q :=
    (hZ ⟨r.ai5.le, le_rfl⟩).symm.trans r.fiI
  refine ⟨Z, j6, r.ai5, r.ad4, ?_, ?_⟩
  · apply r.minimizing.congr
    simpa only [G.aFA] using hZ
  · intro q' hq0 hq1 hmin
    exact (r.ijV q' hq0 (hq1.trans j6) hmin).trans hZ
theorem y4J
    (G : alj F T R p) {τ : ℝ} (hτ : 0 < τ) (hR : τ < R)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ Z, G.gamma Z τ = q →
      Function.Bijective (G.toapa.aGm Z τ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
  let e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) p :=
    ContinuousLinearEquiv.ofFinrankEq rfl
  have he : Qn (𝓡 n) 𝓘(ℝ, Qb (𝓡 n) p) ∞ e := e.contDiff.contMDiff
  have hγ : Qn 𝓘(ℝ, Qb (𝓡 n) p) (𝓡 n) ∞ (fun Z => G.gamma Z τ) := by
    intro Z
    have hn : univ ×ˢ Ioo 0 R ∈ 𝓝 (Z, τ) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hτ, hR⟩
    exact (G.bwt.contMDiffAt hn).comp Z
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hf : Qn (𝓡 n) (𝓡 n) ∞ (fun v => G.gamma (e v) τ) :=
    hγ.comp he
  obtain ⟨q, hq, l7⟩ := Poincare.Manifold.kGh hf hU hne
  refine ⟨q, hq, ?_⟩
  intro Z hZ
  have hbij := l7 (e.symm Z) (by simpa only [e.apply_symm_apply] using hZ)
  have hchain := mfderiv_comp (e.symm Z)
    ((hγ (e (e.symm Z))).mdifferentiableAt (by simp))
    ((he (e.symm Z)).mdifferentiableAt (by simp))
  rw [e.apply_symm_apply] at hchain
  have hsurj : Function.Surjective (G.toapa.aGm Z τ) := by
    intro v
    obtain ⟨w, hw⟩ := hbij.2 v
    have heval := congrArg (fun A => A w) hchain
    exact ⟨mfderiv (𝓡 n) 𝓘(ℝ, Qb (𝓡 n) p) e (e.symm Z) w,
      heval.symm.trans hw⟩
  exact ⟨(LinearMap.injective_iff_surjective (V := Qa ℝ (Fin n))).mpr hsurj,
    hsurj⟩
theorem yCW [Qt M]
    (G : alj F T R p) (Q : aKl F T R)
    {τ : ℝ} (hτ : 0 < τ) (hR : τ < R) :
    Dense {q | (q, τ) ∈ G.cBb} := by
  obtain ⟨V, hV, y4K, _, eVN⟩ := Q.mcL p τ hτ hR
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨q, ⟨hqU, hqV⟩, cfr⟩ := G.y4J hτ hR
    (hU.inter hV) (y4K.inter_open_nonempty U hU hUne)
  obtain ⟨r⟩ := eVN q hqV
  obtain ⟨Z, hZ, hmin⟩ := G.y4I r
  have hs : (Z, τ) ∈ G.aJi.source :=
    G.cuh.symm ▸ (show (Z, τ) ∈ G.toapa.ahS from
      ⟨hmin, cfr Z hZ⟩)
  refine ⟨q, hqU, ?_⟩
  have ht := G.aJi.map_source hs
  simpa only [G.cgM, hZ, cBb, mem_ofPred_eq] using ht
end PoincareMT.alj
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem fp5 (jo : kD.{u})
    (D : aO g) (p : M) (u v w z : Qb (𝓡 n) p) :
    D.jW p u v w z = -D.jW p v u w z := by
  have hs := (jo.acO n M g D).2.2.2.1
  rw [(hs p u v w z).2.1, (hs p w z u v).1, (hs p w z v u).2.1]
theorem zct (jo : kD.{u})
    (D : aO g) (p : M) (a u v w z : Qb (𝓡 n) p) :
    D.j7 D.wX p ![a, u, v, w, z] =
      -D.j7 D.wX p ![a, v, u, w, z] := by
  have hR := (jo.acO n M g D).1
  let P := bsW D p a
  have heq : (fun q ↦ deN D hR p u w q v z) =
      -(fun q ↦ deN D hR p v w q u z) := by
    funext q
    simp only [Pi.neg_apply, iFR]
    exact fp5 jo D q _ _ _ _
  have hd : mvfderiv (𝓡 n) (fun q ↦ deN D hR p u w q v z) p a =
      -mvfderiv (𝓡 n) (fun q ↦ deN D hR p v w q u z) p a := by
    rw [heq, mvfderiv_neg]
    rfl
  rw [iFP, iFP] at hd
  change _ + D.jW p (P u) v w z + D.jW p u (P v) w z +
      D.jW p u v (P w) z + D.jW p u v w (P z) =
      -(_ + D.jW p (P v) u w z + D.jW p v (P u) w z +
        D.jW p v u (P w) z + D.jW p v u w (P z)) at hd
  rw [fp5 jo D p (P v) u w z,
    fp5 jo D p v (P u) w z,
    fp5 jo D p v u (P w) z,
    fp5 jo D p v u w (P z)] at hd
  linarith
theorem zcu (jo : kD.{u})
    (D : aO g) (p : M) (a u v w z : Qb (𝓡 n) p) :
    D.j7 D.wX p ![a, u, v, w, z] =
      -D.j7 D.wX p ![a, u, v, z, w] := by
  have hR := (jo.acO n M g D).1
  have hs := (jo.acO n M g D).2.2.2.1
  let P := bsW D p a
  have heq : (fun q ↦ deN D hR p u w q v z) =
      -(fun q ↦ deN D hR p u z q v w) := by
    funext q
    simp only [Pi.neg_apply, iFR]
    exact (hs q _ _ _ _).1
  have hd : mvfderiv (𝓡 n) (fun q ↦ deN D hR p u w q v z) p a =
      -mvfderiv (𝓡 n) (fun q ↦ deN D hR p u z q v w) p a := by
    rw [heq, mvfderiv_neg]
    rfl
  rw [iFP, iFP] at hd
  change _ + D.jW p (P u) v w z + D.jW p u (P v) w z +
      D.jW p u v (P w) z + D.jW p u v w (P z) =
      -(_ + D.jW p (P u) v z w + D.jW p u (P v) z w +
        D.jW p u v (P z) w + D.jW p u v z (P w)) at hd
  rw [(hs p (P u) v z w).1, (hs p u (P v) z w).1,
    (hs p u v (P z) w).1, (hs p u v z (P w)).1] at hd
  linarith
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem zcG (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) (K : ℝ) (hK : D.iQ x ≤ K) :
    |D.e4 x v w| ≤ (n : ℝ) * K * g.cV x v * g.cV x w := by
  apply (qhq jo g D x v w).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg n))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
theorem y9l (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (x : M)
    (K : ℝ) (hK : D.iQ x ≤ K) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * K :=
  (jCN jo g D x).trans
    (mul_le_mul_of_nonneg_left hK (sq_nonneg _))
theorem y9u (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (x : M)
    (v : Qb (𝓡 n) x) (K : ℝ) (hK : D.iQ x ≤ K) :
    |D.e4 x v v| ≤ (n : ℝ) * K * g.inner x v v := by
  have hpos : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have hn : (g.cV x v) ^ 2 = g.inner x v v := Real.sq_sqrt hpos
  calc
    _ ≤ (n : ℝ) * K * g.cV x v * g.cV x v :=
      zcG jo g D x v v K hK
    _ = _ := by rw [← hn]; ring
theorem y9c {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b K : ℝ)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (ko : Set.Icc (T - b) T ⊆ J)
    (hbound : ∀ s ∈ Set.Icc (T - b) T, ∀ x : M,
      (F.connection s).iQ x ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc (T - b) T)
    (x : M) (v : Qb (𝓡 n) x) :
    Real.exp (-(2 * (n : ℝ) * K * b)) * (F.metric T).inner x v v ≤
        (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * b) * (F.metric T).inner x v v := by
  let c : ℝ := 2 * (n : ℝ) * K
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg (r : ℝ) : 0 ≤ (F.metric r).inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((F.metric r).pos x v hv).le
  have acM := jo.aj0 n M J F t T K (ko ht)
    (ko ⟨by linarith, le_rfl⟩) ht.2 hK
    (fun s hs y ↦ hbound s ⟨ht.1.trans hs.1, hs.2⟩ y) x v
  have hm : Real.exp (-(c * (T - t))) * (F.metric t).inner x v v ≤
        (F.metric T).inner x v v ∧
      (F.metric T).inner x v v ≤ Real.exp (c * (T - t)) * (F.metric t).inner x v v := by
    simpa [c, neg_mul] using acM
  have hlo : Real.exp (-(c * (T - t))) * (F.metric T).inner x v v ≤
      (F.metric t).inner x v v := by
    calc
      _ ≤ Real.exp (-(c * (T - t))) *
          (Real.exp (c * (T - t)) * (F.metric t).inner x v v) :=
        mul_le_mul_of_nonneg_left hm.2 (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hhi : (F.metric t).inner x v v ≤
      Real.exp (c * (T - t)) * (F.metric T).inner x v v := by
    calc
      _ = Real.exp (c * (T - t)) *
          (Real.exp (-(c * (T - t))) * (F.metric t).inner x v v) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.1 (Real.exp_nonneg _)
  have hcb : c * (T - t) ≤ c * b := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcb)) (hg T)).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcb) (hg T))
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qeX (α : ℝ → M) (D : Set ℝ)
    (hD : IsOpen D) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (L c : ℝ) (hc : c ∈ Set.Ioo 0 L) (hI : Set.Icc 0 L ⊆ D) (v : Q) :
    let e := chartAt Q (α c)
    ∃ (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (ρ : ℝ),
      IsOpen U ∧ 0 < ρ ∧ Set.Icc 0 L ×ˢ Set.Ioo (-ρ) ρ ⊆ U ∧
      Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f U ∧
      (∀ s ∈ Set.Icc 0 L, f (s, 0) = α s) ∧
      (∀ u, f (0, u) = α 0) ∧ (∀ u, f (L, u) = α L) ∧
      (∀ u, f (c, u) = e.symm (e (α c) + u • v)) ∧
      (jV (n := n) (fun u ↦ f (c, u)) 0 : Q) =
        mfderiv (𝓡 n) (𝓡 n) e.symm (e (α c)) v := by
  let e := chartAt Q (α c)
  let y0 := e (α c)
  let base : ℝ × ℝ → M := fun z ↦ α z.2
  have hbase : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ base (Set.univ ×ˢ D) :=
    hα.comp contDiff_snd.contMDiff.contMDiffOn (fun z hz ↦ hz.2)
  obtain ⟨Φ, Ω, N, hΩ, hN, h0N, hNΩ, hΦ, _, hleft, hright, hmark, hcenter⟩ :=
    qeY base (Set.univ ×ˢ D)
      (isOpen_univ.prod hD) hbase 0 L c hc (fun s hs ↦ ⟨Set.mem_univ _, hI hs⟩)
  let k : ℝ × ℝ → (ℝ × Q) × ℝ := fun z ↦ ((0, y0 + z.2 • v), z.1)
  have hk : ContDiff ℝ ∞ k :=
    (contDiff_const.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))).prodMk
      contDiff_fst
  let f : ℝ × ℝ → M := Φ ∘ k
  let U := k ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage hk.continuous
  have hf : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ f U :=
    hΦ.comp hk.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have w8 : Ja (fun u : ℝ ↦ ((0 : ℝ), y0 + u • v)) :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have iJ : ∀ᶠ u : ℝ in 𝓝 0, ((0 : ℝ), y0 + u • v) ∈ N := by
    apply w8.continuousAt.preimage_mem_nhds
    simpa only [zero_smul, add_zero] using hN.mem_nhds h0N
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.mp iJ
  have u7 (u : ℝ) (hu : u ∈ Set.Ioo (-ρ) ρ) : ((0 : ℝ), y0 + u • v) ∈ N := by
    apply hρN
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hu
  refine ⟨f, U, ρ, hU, hρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hNΩ ⟨u7 z.2 hz.2, hz.1⟩
  · convert! hf using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  · intro s hs
    simpa only [f, Function.comp_apply, k, zero_smul, add_zero] using
      hcenter (0, y0) h0N s hs
  · intro u
    exact hleft 0 (y0 + u • v)
  · intro u
    exact hright 0 (y0 + u • v)
  · intro u
    exact hmark 0 (y0 + u • v)
  · have heq : (fun u ↦ f (c, u)) = fun u ↦ e.symm (y0 + u • v) :=
      funext (fun u ↦ hmark 0 (y0 + u • v))
    rw [heq]
    apply d6j
    have lC : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact (lC.contMDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source Q (α c))))).mdifferentiableAt
        (by simp)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
@[simp] theorem j2O (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    (bGx A Z W b hb hmax).toaqx.ac1 =
      A.wJ Z := by
  funext s
  simp only [aqx.ac1, qeD, zero_smul, add_zero]
set_option backward.isDefEq.respectTransparency false in
theorem y4R (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    (atq (bGx A Z W b hb hmax).toaqx 0 :
      Qa ℝ (Fin n)) = 0 := by
  have heq : (fun u : ℝ ↦ A.wJ (Z + u • W) 0) = fun _ : ℝ ↦ p :=
    funext fun u ↦ A.bFX (Z + u • W)
  have aev := congrArg (fun α : ℝ → M ↦
    (jV (n := n) α 0 : Qa ℝ (Fin n))) heq
  exact aev.trans (by simp [jV])
set_option backward.isDefEq.respectTransparency false in
theorem y4S (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    (atq (bGx A Z W b hb hmax).toaqx
        (Real.sqrt b) : Qa ℝ (Fin n)) = A.aGm Z b W := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have heq : (fun u : ℝ ↦ A.wJ (Z + u • W) (Real.sqrt b)) =
      (fun u : ℝ ↦ A.gamma (Z + u • W) b) := by
    funext u
    simpa only [Real.sq_sqrt hb.le] using A.azL (Z + u • W) (Real.sqrt b)
      ⟨Real.sqrt_nonneg b, Real.sqrt_lt_sqrt hb.le hmax⟩
  have aev := congrArg (fun α : ℝ → M ↦
    (jV (n := n) α 0 : Qa ℝ (Fin n))) heq
  have hdiff := (ijv A Z b hb hmax).mdifferentiableAt
    (by simp)
  have hchain := d6j (fun V ↦ A.gamma V b) Z W hdiff
  exact aev.trans hchain
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b : ℝ} {p : adA F T a b}
set_option backward.isDefEq.respectTransparency false in
theorem qez (V : aqx F T a b p) :
    let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
    IsOpen U ∧ abF a b ⊆ U ∧
      Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun s ↦ (⟨V.ac1 s, atq V s⟩ :
          TangentBundle (𝓡 n) M)) U := by
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  let f : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  have hf : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ f V.awH := by
    convert! V.azM using 1 <;>
      simp only [f, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qn (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ)) ∞
      (fun s : ℝ ↦ (s, (0 : ℝ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hzero : (0 : ℝ) ∈ Set.Ioo (-V.radius) V.radius :=
    ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  refine ⟨V.aKW.preimage (continuous_id.prodMk continuous_const),
    fun s hs ↦ V.aA2 ⟨hs, hzero⟩, ?_⟩
  exact (fd6 f V.awH V.aKW hf).comp
    hi.contMDiffOn (fun s (hs : s ∈ U) ↦ hs)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
omit [Qf (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem j2V {γ δ : ℝ → M} {I : Set ℝ} {s : ℝ}
    (heq : Set.EqOn γ δ I) (hs : s ∈ I) (hI : UniqueDiffWithinAt ℝ I s)
    (hγ : Qi (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (hδ : Qi (𝓘(ℝ, ℝ)) (𝓡 n) δ s) :
    (jV (n := n) γ s : V) = jV (n := n) δ s := by
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
    (fun r hr ↦ heq hr) hs
  rw [mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt hγ,
    mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt hδ] at hd
  exact congrArg (fun L : ℝ →L[ℝ] V ↦ L 1) hd
variable {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem mkn (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    Set.EqOn (A.cKE Z b hb hmax).path.curve (A.wJ Z)
      (abF 0 b) := by
  intro s hs
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have aJh : s < Real.sqrt iE := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
  exact ((A.cKE Z b hb hmax).path.agrees s hs).trans
    ((congrFun (A.aFA Z b hb hmax) (s ^ 2)).trans
      (A.azL Z s ⟨hs0, aJh⟩).symm)
theorem eQZ (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) :
    (jV (n := n) (A.wJ Z) 0 : V) = (2 : ℝ) • Z := by
  have hcast (x y : M) (h : x = y) (v : Qb (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  have hi := A.doj Z
  rw [hcast] at hi
  exact hi
theorem mko (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    aQr (n := n) (A.cKE Z b hb hmax).path.curve 0 =
      Bundle.TotalSpace.mk' V p ((2 : ℝ) • Z) := by
  let R := A.cKE Z b hb hmax
  let K := abF 0 b
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have hzero : (0 : ℝ) ∈ K := by rw [hK]; exact ⟨le_rfl, Real.sqrt_nonneg b⟩
  have chz : UniqueDiffOn ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have heq := mkn A Z b hb hmax
  have hx : R.path.curve 0 = p := (heq hzero).trans (A.bFX Z)
  have hR : Qi (𝓘(ℝ, ℝ)) (𝓡 n) R.path.curve 0 :=
    (R.path.smooth.contMDiffAt
      (R.path.acq.mem_nhds (R.path.adn hzero))).mdifferentiableAt (by simp)
  have hA := (dCA A Z 0
    ⟨le_rfl, Real.sqrt_pos.mpr (hb.trans hmax)⟩).mdifferentiableAt (by simp)
  have hv := j2V heq hzero (chz 0 hzero) hR hA
  exact Bundle.TotalSpace.ext hx (heq_of_eq (hv.trans (eQZ A Z)))
theorem j2W (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (heq : Set.EqOn (A.gamma Z) (A.gamma W) (Set.Icc 0 b)) : Z = W := by
  let K := Set.Icc 0 (Real.sqrt b)
  have hroot : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have iFi : Real.sqrt b < Real.sqrt iE := Real.sqrt_lt_sqrt hb.le hmax
  have hzero : (0 : ℝ) ∈ K := ⟨le_rfl, hroot.le⟩
  have j2X : Set.EqOn (A.wJ Z) (A.wJ W) K := by
    intro s hs
    have aJh : s < Real.sqrt iE := hs.2.trans_lt iFi
    have hsq : s ^ 2 ∈ Set.Icc 0 b := by
      refine ⟨sq_nonneg s, ?_⟩
      nlinarith [hs.1, hs.2, Real.sq_sqrt hb.le]
    exact (A.azL Z s ⟨hs.1, aJh⟩).trans
      ((heq hsq).trans (A.azL W s ⟨hs.1, aJh⟩).symm)
  have hd (Y : Qb (𝓡 n) p) :=
    (dCA A Y 0
      ⟨le_rfl, Real.sqrt_pos.mpr (hb.trans hmax)⟩).mdifferentiableAt (by simp)
  have hv := j2V j2X hzero
    (uniqueDiffOn_Icc hroot 0 hzero) (hd Z) (hd W)
  have htwo : (2 : ℝ) • Z = (2 : ℝ) • W :=
    (eQZ A Z).symm.trans
      (hv.trans (eQZ A W))
  exact (smul_right_injective (M := TangentSpace (𝓡 n) p) (by norm_num : (2 : ℝ) ≠ 0)) htwo
end PoincareMT.xT
end
section
open MeasureTheory
namespace PoincareMT.abG
theorem y3T (n : ℕ) :
    Integrable (fun Z : Qa ℝ (Fin n) ↦ Real.exp (-‖Z‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) (b := 1) (by norm_num) 0 0
  simpa only [zero_mul, add_zero, neg_one_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, RCLike.re_eq_complex_re, Complex.exp_ofReal_re] using hc.re
theorem gAu (n : ℕ) :
    Integrable (fun Z : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖Z‖ ^ 2)) :=
  (y3T n).const_mul _
theorem j2H (n : ℕ) (Z : Qa ℝ (Fin n)) :
    0 < (2 : ℝ) ^ n * Real.exp (-‖Z‖ ^ 2) :=
  mul_pos (pow_pos (by norm_num) n) (Real.exp_pos _)
theorem ijw (n : ℕ) :
    (∫ Z : Qa ℝ (Fin n), (2 : ℝ) ^ n * Real.exp (-‖Z‖ ^ 2)) =
      bFY n := by
  have afr : (∫ Z : Qa ℝ (Fin n), Real.exp (-‖Z‖ ^ 2)) =
      Real.pi ^ ((n : ℝ) / 2) := by
    simpa only [neg_one_mul, div_one, finrank_euclideanSpace, Fintype.card_fin] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Qa ℝ (Fin n))
        (b := 1) (by norm_num))
  have aCV : (4 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
      Real.rpow_natCast]
  rw [integral_const_mul, afr]
  delta bFY
  rw [Real.rpow_eq_pow, Real.mul_rpow (by norm_num) Real.pi_pos.le, aCV]
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
noncomputable def aym (G : alj F T iE p) (τ : ℝ) :
    Qg (Qa ℝ (Fin n)) M := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  exact
    ((apY (F.metric T) p).toHomeomorph).transOpenPartialHomeomorph
    (f1S G.aJi
      (fun z ↦ congrArg Prod.snd (G.cgM z)) G.fQO τ)
theorem drE (G : alj F T iE p) (τ : ℝ)
    (z : Qa ℝ (Fin n)) :
    aym G τ z = G.gamma (apY (F.metric T) p z) τ := by
  change (f1S G.aJi
      (fun z ↦ congrArg Prod.snd (G.cgM z)) G.fQO τ)
      (apY (F.metric T) p z) = _
  change (G.aJi (apY (F.metric T) p z, τ)).1 = _
  rw [G.cgM]
theorem dGi (G : alj F T iE p) (τ : ℝ) :
    (aym G τ).source =
      {z | (apY (F.metric T) p z, τ) ∈ G.toapa.ahS} := by
  simp [aym, f1S, G.cuh]
set_option backward.isDefEq.respectTransparency false in
theorem mjO (G : alj F T iE p) (τ : ℝ) :
    Qd (𝓡 n) (𝓡 n) ∞ (aym G τ)
      (aym G τ).source := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  have hs := y2r G.aJi
    (fun z ↦ congrArg Prod.snd (G.cgM z)) G.fQO τ
    G.qdI
  have hcomp := hs.comp β.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ hx ↦ hx)
  exact hcomp
set_option backward.isDefEq.respectTransparency false in
theorem qdJ (G : alj F T iE p) (τ : ℝ) :
    Qd (𝓡 n) (𝓡 n) ∞ (aym G τ).symm
      (aym G τ).target := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  have hs := y2s G.aJi
    (fun z ↦ congrArg Prod.snd (G.cgM z)) G.fQO τ
    G.qdK
  have hcomp := β.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn hs
  exact hcomp
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def iE4 (F : bY n M J) (T : ℝ) (q₀ : M)
    (w : Qa ℝ (Fin n) × ℝ) : ℝ :=
  (F.connection (T - w.2)).aF ((extChartAt (𝓡 n) q₀).symm w.1)
set_option backward.isDefEq.respectTransparency false in
theorem y2U (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (h : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (fun w : Qb (𝓡 n) p × ℝ ↦
      G.toapa.action w.1 w.2) z (h, 0) =
        2 * Real.sqrt z.2 * bGw F T q₀
          (aY9 G q₀ z, z.2)
          (fderiv ℝ (aY9 G q₀) z (0, 1))
          (fderiv ℝ (aY9 G q₀) z (h, 0)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hA := (G.cSo.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).differentiableAt (by simp)
  rw [gMv hA h,
    G.iCt z.1 z.2 hz.2.1 hz.2.2 h,
    f1R G q₀ z hz hq h,
    fpW G q₀ z hz hq]
  dsimp only [bGw, aY9]
  rw [(extChartAt (𝓡 n) q₀).left_inv (by simpa only [extChartAt_source] using hq),
    eei q₀ (G.gamma z.1 z.2, z.2) hq]
set_option backward.isDefEq.respectTransparency false in
theorem qdX (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (fun w : Qb (𝓡 n) p × ℝ ↦
      G.toapa.action w.1 w.2) z (0, 1) =
        Real.sqrt z.2 *
          (iE4 F T q₀ (aY9 G q₀ z, z.2) +
            bGw F T q₀ (aY9 G q₀ z, z.2)
              (fderiv ℝ (aY9 G q₀) z (0, 1))
              (fderiv ℝ (aY9 G q₀) z (0, 1))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hA := (G.cSo.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).differentiableAt (by simp)
  have ht := (dGk hA).unique
    (G.d8X z.1 z.2 hz.2.1 hz.2.2)
  rw [ht]
  unfold aBX
  rw [fpW G q₀ z hz hq]
  dsimp only [iE4, bGw, aY9]
  rw [(extChartAt (𝓡 n) q₀).left_inv (by simpa only [extChartAt_source] using hq),
    eei q₀ (G.gamma z.1 z.2, z.2) hq]
set_option backward.isDefEq.respectTransparency false in
theorem qc9
    (ko : Icc (T - iE) T ⊆ J)
    (G : alj F T iE p)
    (z : Qb (𝓡 n) p × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (aqb : Function.Bijective (G.toapa.aGm z.1 z.2)) :
    Qq ℝ ∞ (iE4 F T (G.gamma z.1 z.2))
      (extChartAt (𝓡 n) (G.gamma z.1 z.2) (G.gamma z.1 z.2), z.2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
  let q₀ := G.gamma z.1 z.2
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source :=
    mem_chart_source _ _
  refine y2V (z₀ := z)
    (eXz G q₀ z hz hq)
    (G.cSo.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz))
    (f1M (F := F) ko q₀ hz.2.1 hz.2.2) hz.2.1
    (qdH G q₀ z hz hq aqb) ?_
  have hγ := (G.bwt.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).continuousAt
  filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz,
    hγ ((chartAt (Qa ℝ (Fin n)) q₀).open_source.mem_nhds hq)] with w hw hqw
  exact qdX G q₀ w hw hqw
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def cn7 (G : alj F T iE p)
    (z : Qb (𝓡 n) p × ℝ) : Qa ℝ (Fin n) :=
  extChartAt (𝓡 n) p (G.wJ z.1 z.2)
set_option backward.isDefEq.respectTransparency false in
theorem iE9 (G : alj F T iE p)
    (z : Qb (𝓡 n) p × ℝ) (hz : z ∈ G.awH)
    (hq : G.wJ z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qq ℝ ∞ (cn7 G) z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hQ := G.azM.contMDiffAt (G.aKW.mem_nhds hz)
  have he := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hq).comp z hQ
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at he
  exact he.contDiffAt
theorem j2E (G : alj F T iE p)
    (hmax : 0 < iE) (Z : Qb (𝓡 n) p) : (Z, 0) ∈ G.awH :=
  G.aA2 ⟨mem_univ _, le_rfl, Real.sqrt_pos.2 hmax⟩
theorem y2N (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) : cn7 G (Z, 0) = extChartAt (𝓡 n) p p := by
  simp only [cn7, G.bFX]
set_option backward.isDefEq.respectTransparency false in
theorem y2O {q : M} (hq : q = p)
    (v : Qb (𝓡 n) q) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q v =
      (hq ▸ v : Qb (𝓡 n) p) := by
  subst q
  rw [mfderiv_extChartAt_self]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem qdQ (G : alj F T iE p)
    (hmax : 0 < iE) (Z : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (cn7 G) (Z, 0) (0, 1) =
      (2 : ℝ) • ((trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) p).continuousLinearMapAt ℝ p Z) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hz := j2E G hmax Z
  have hq : G.wJ Z 0 ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
    rw [G.bFX]
    exact mem_chart_source _ _
  have hQ := G.azM.contMDiffAt (G.aKW.mem_nhds hz)
  have ht : Qi (𝓘(ℝ, ℝ)) (𝓡 n) (G.wJ Z) 0 :=
    (hQ.comp (0 : ℝ) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : ℝ) (mdifferentiableAt_extChartAt hq) ht
  rw [mfderiv_eq_fderiv] at hc
  have hd := dGk
    ((iE9 G (Z, 0) hz hq).differentiableAt (by simp))
  rw [← hd.deriv]
  change fderiv ℝ ((extChartAt (𝓡 n) p) ∘ G.wJ Z) 0 1 = _
  rw [hc]
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (G.wJ Z 0)
    (jV (G.wJ Z) 0) = _
  rw [y2O (G.bFX Z), G.doj,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
    mfderiv_extChartAt_self]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem y2P
    (G : alj F T iE p) (hmax : 0 < iE)
    (Z W : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Tendsto (fun s : ℝ ↦ s⁻¹ • fderiv ℝ (cn7 G) (Z, s) (W, 0))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℝ) • ((trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) p).continuousLinearMapAt ℝ p W))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let L : Qb (𝓡 n) p →L[ℝ] Qa ℝ (Fin n) :=
    (2 : ℝ) • (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).continuousLinearMapAt ℝ p
  apply y2K L
    ((iE9 G (Z, 0) (j2E G hmax Z)
      (by simpa only [G.bFX] using mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
      ).of_le (by decide))
    (y2N G)
  exact qdQ G hmax
end PoincareMT.abG
end
section
open MeasureTheory
open scoped ENNReal
namespace PoincareMT.abG
theorem d7Z (n : ℕ) :
    Measure.IsAddHaarMeasure
      (Measure.hausdorffMeasure (n : ℝ) : Measure (Qa ℝ (Fin n))) := by
  simpa using (inferInstance : Measure.IsAddHaarMeasure
    (Measure.hausdorffMeasure (Module.finrank ℝ (Qa ℝ (Fin n)) : ℝ) :
      Measure (Qa ℝ (Fin n))))
theorem fNM (n : ℕ) :
    0 < Measure.hausdorffMeasure (n : ℝ)
      (Metric.ball (0 : Qa ℝ (Fin n)) 1) := by
  let := d7Z n
  exact Metric.measure_ball_pos _ _ zero_lt_one
theorem eO1 (n : ℕ) :
    Measure.hausdorffMeasure (n : ℝ)
      (Metric.ball (0 : Qa ℝ (Fin n)) 1) < ∞ := by
  let := d7Z n
  exact measure_ball_lt_top
theorem edN (n : ℕ) : 0 < aO1 n :=
  ENNReal.div_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    (eO1 n).ne
theorem euclideanVolumeCalibration_smul_hausdorff (n : ℕ) :
    aO1 n •
      (Measure.hausdorffMeasure (n : ℝ) : Measure (Qa ℝ (Fin n))) = volume := by
  let H : Measure (Qa ℝ (Fin n)) := Measure.hausdorffMeasure (n : ℝ)
  let : Measure.IsAddHaarMeasure H := d7Z n
  let c : NNReal := Measure.addHaarScalarFactor volume H
  have ePK : (volume : Measure (Qa ℝ (Fin n))) = c • H :=
    Measure.isAddLeftInvariant_eq_smul volume H
  have hball := congrArg
    (fun μ : Measure (Qa ℝ (Fin n)) ↦ μ (Metric.ball 0 1)) ePK
  have hc : aO1 n = (c : ℝ≥0∞) := by
    unfold aO1
    rw [hball]
    exact ENNReal.mul_div_cancel_right (fNM n).ne'
      (eO1 n).ne
  rw [hc]
  exact ePK.symm
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
theorem aMc {f g : M → ℝ} {q : M}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv (𝓡 n) f q = mvfderiv (𝓡 n) g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))]
theorem y0C {g : RiemannianMetric n M}
    (D : aO g) {f h : M → ℝ} {q : M}
    (heq : f =ᶠ[𝓝 q] h)
    (X Y : (x : M) → Qb (𝓡 n) x) :
    D.axg f X Y q = D.axg h X Y q := by
  have aaL : (fun x ↦ mvfderiv (𝓡 n) f x (Y x)) =ᶠ[𝓝 q]
      (fun x ↦ mvfderiv (𝓡 n) h x (Y x)) := by
    filter_upwards [heq.eventuallyEq_nhds] with x hx
    rw [aMc hx]
  unfold aO.axg
  rw [aMc aaL, aMc heq]
theorem dMH {g : RiemannianMetric n M}
    (D : aO g) {f h : M → ℝ} {q : M}
    (heq : f =ᶠ[𝓝 q] h) (v w : Qb (𝓡 n) q) :
    D.k8 f q v w = D.k8 h q v w :=
  y0C D heq _ _
theorem aUf {g : RiemannianMetric n M}
    (D : aO g) {f h : M → ℝ} {q : M}
    (heq : f =ᶠ[𝓝 q] h) : D.laplacian f q = D.laplacian h q := by
  unfold aO.laplacian
  exact Finset.sum_congr rfl fun _ _ ↦ dMH D heq _ _
variable {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {τ : ℝ}
theorem qc8
    (r : aZQ F T iE p q τ) :
    r.representative =ᶠ[𝓝 (q, τ)]
      (fun z : M × ℝ ↦ aat F T p z.1 z.2) :=
  Filter.eventuallyEq_of_mem (r.a5x.mem_nhds r.aCc)
    r.cbo
theorem gMr
    (r : aZQ F T iE p q τ) :
    (fun s ↦ r.representative (q, s)) =ᶠ[𝓝 τ]
      (fun s ↦ aat F T p q s) :=
  (qc8 r).comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
theorem j2x
    (r : aZQ F T iE p q τ) :
    (fun x ↦ r.representative (x, τ)) =ᶠ[𝓝 q]
      (fun x ↦ aat F T p x τ) :=
  (qc8 r).comp_tendsto
    (continuous_id.prodMk continuous_const).continuousAt
theorem iE1
    (r : aZQ F T iE p q τ) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun x ↦ aat F T p x τ) q :=
  r.dSj.congr_of_eventuallyEq
    (j2x r).symm
theorem y0h
    (r : aZQ F T iE p q τ) :
    Qr (fun s ↦ aat F T p q s)
      (deriv (fun s ↦ aat F T p q s) τ) τ := by
  obtain ⟨d, hd⟩ := r.fUl_derivative
  have h := hd.congr_of_eventuallyEq (gMr r).symm
  exact h.differentiableAt.hasDerivAt
theorem j2y
    (r : aZQ F T iE p q τ) :
    aTL F T r.representative τ q =
      aTL F T
        (fun z ↦ aat F T p z.1 z.2) τ q := by
  unfold aTL
  rw [aMc (j2x r)]
theorem mjJ
    (r : aZQ F T iE p q τ) :
    cic F T r.representative τ q =
      cic F T
        (fun z ↦ aat F T p z.1 z.2) τ q :=
  aUf _ (j2x r)
theorem y0D [Qt M]
    (akk : aKl F T iE)
    (r : aZQ F T iE p q τ) :
    0 ≤ deriv (fun s ↦ aat F T p q s) τ -
        cic F T (fun z ↦ aat F T p z.1 z.2) τ q +
        aTL F T (fun z ↦ aat F T p z.1 z.2) τ q -
        (F.connection (T - τ)).aF q + (n : ℝ) / (2 * τ) ∧
      2 * cic F T (fun z ↦ aat F T p z.1 z.2) τ q -
        aTL F T (fun z ↦ aat F T p z.1 z.2) τ q +
        (F.connection (T - τ)).aF q +
        (aat F T p q τ - (n : ℝ)) / τ ≤ 0 := by
  have h := (akk.dFZ p q τ r).2.2.2.2
  rw [(gMr r).deriv_eq, mjJ r,
    j2y r, r.cbo (q, τ) r.aCc] at h
  exact h
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem y0m {γ η : ℝ → M} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] η) : aBX F T γ s = aBX F T η s := by
  unfold aBX jV
  rw [h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n), h.eq_of_nhds]
theorem fgo {a b : ℝ} {γ η : ℝ → M} (hab : a ≤ b)
    (h : Set.EqOn γ η (Set.Icc a b)) :
    ag4 F T a b γ = ag4 F T a b η := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro s hs
  apply y0m
  exact Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    (fun x hx ↦ h ⟨hx.1.le, hx.2.le⟩)
theorem eQ0 {a b : ℝ} {γ η : adA F T a b}
    (hγ : aEx F T a b γ)
    (h : Set.EqOn γ.curve η.curve (Set.Icc a b)) :
    aEx F T a b η := by
  intro path hstart j6
  have ha := h ⟨le_rfl, γ.ordered.le⟩
  have hb := h ⟨γ.ordered.le, le_rfl⟩
  rw [← fgo γ.ordered.le h]
  exact hγ path (hstart.trans ha.symm) (j6.trans hb.symm)
variable [Qt M] {p : M}
theorem f1K (hL : an6 F T iE)
    (G : alj F T iE p) (q : M) (τ : ℝ)
    (hτ : 0 < τ) (hmax : τ < iE) :
    ∃ Z : Qb (𝓡 n) p,
      G.gamma Z τ = q ∧
      aEx F T 0 τ (G.path Z τ hτ hmax) ∧
      aat F T p q τ = G.toapa.action Z τ / (2 * Real.sqrt τ) := by
  obtain ⟨path, hp, hq, hmin, uj⟩ := hL.c0N τ hτ hmax.le p q
  obtain ⟨Z, hZ, _⟩ := G.fQP τ hτ hmax path hp hmin
  have abf : Set.EqOn path.curve (G.path Z τ hτ hmax).curve (Set.Icc 0 τ) := by
    rw [G.aFA]
    exact hZ
  refine ⟨Z, (hZ ⟨hτ.le, le_rfl⟩).symm.trans hq, eQ0 hmin abf, ?_⟩
  exact uj.trans (congrArg (fun a : ℝ ↦ a / (2 * Real.sqrt τ))
    (fgo hτ.le hZ))
theorem iE0 (hL : an6 F T iE)
    (G : alj F T iE p) (Z : Qb (𝓡 n) p) (τ : ℝ)
    (hτ : 0 < τ) (hmax : τ < iE) :
    aat F T p (G.gamma Z τ) τ ≤
      G.toapa.action Z τ / (2 * Real.sqrt τ) := by
  obtain ⟨path, hp, hq, hmin, uj⟩ :=
    hL.c0N τ hτ hmax.le p (G.gamma Z τ)
  have hstart : (G.path Z τ hτ hmax).curve 0 = path.curve 0 := by
    rw [G.aFA, G.bfQ, hp]
  have j6 : (G.path Z τ hτ hmax).curve τ = path.curve τ := by
    rw [G.aFA, hq]
  have hcomp := hmin (G.path Z τ hτ hmax) hstart j6
  rw [G.aFA] at hcomp
  rw [uj]
  exact div_le_div_of_nonneg_right hcomp
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg τ))
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {τ : ℝ}
theorem y0b
    (B : cKD F T p q τ) :
    UpperSemicontinuousAt (fun z : M × ℝ ↦ aat F T p z.1 z.2) (q, τ) := by
  intro c hc
  have hBc : B.representative (q, τ) < c := B.touches.trans_lt hc
  have iJ := B.eQ7.continuousAt
    (eventually_lt_nhds hBc)
  filter_upwards [B.a5x.mem_nhds B.aCc, iJ] with z hz hzc
  exact (B.dominates z hz).trans_lt hzc
theorem mjG [Qt M]
    (akk : aKl F T iE)
    (hτ : 0 < τ) (hmax : τ < iE) :
    UpperSemicontinuousAt (fun z : M × ℝ ↦ aat F T p z.1 z.2) (q, τ) := by
  obtain ⟨B, _⟩ := akk.mjH p q τ hτ hmax 1 zero_lt_one
  exact y0b B
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem j0A
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Qj f U) {C : ℝ≥0}
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qi (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    {x₀ x y : M} {r : ℝ≥0}
    (hball : ∀ q, g.edist x₀ q < (r : ℝ≥0∞) + r + r → q ∈ U)
    (hx : g.edist x₀ x < r) (hy : g.edist x₀ y < r) :
    edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : g.edist x y < (r : ℝ≥0∞) + r := by
    calc
      g.edist x y ≤ g.edist x x₀ + g.edist x₀ y :=
        Manifold.riemannianEDist_triangle
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add
        (by simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hx) hy
  let : (𝓝[>] (g.edist x y)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hd⟩
  have hlim : Tendsto (fun R : ℝ≥0∞ ↦ (C : ℝ≥0∞) * R)
      (𝓝[>] (g.edist x y)) (𝓝 ((C : ℝ≥0∞) * g.edist x y)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hd)] with R hR a2H
  obtain ⟨γ, hγx, hγy, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
      (I := 𝓡 n) hR zero_lt_one
  have hγU : MapsTo γ (Icc 0 1) U := by
    intro t ht
    apply hball
    have hprefix : g.edist x (γ t) ≤ g.pathELength γ 0 1 :=
      (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγx rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2)
    calc
      g.edist x₀ (γ t) ≤ g.edist x₀ x + g.edist x (γ t) :=
        Manifold.riemannianEDist_triangle
      _ ≤ g.edist x₀ x + g.pathELength γ 0 1 := add_le_add_right hprefix _
      _ < (r : ℝ≥0∞) + (r + r) :=
        ENNReal.add_lt_add hx (uj.trans a2H)
      _ = (r : ℝ≥0∞) + r + r := (add_assoc _ _ _).symm
  have abf := meY g hf C.coe_nonneg hsupport hγ hγU
  simp only [hγx, hγy, ENNReal.ofReal_coe_nnreal] at abf
  exact abf.trans (mul_le_mul_right uj.le _)
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qt M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y04
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J)
    (z : M × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ z ∈ N ∧ N ⊆ univ ×ˢ Ioo 0 iE ∧
      ∃ C D : ℝ≥0, ∀ w ∈ N, ∃ B : cKD F T p w.1 w.2,
        |deriv (fun s ↦ B.representative (w.1, s)) w.2| ≤ D ∧
          ∀ v : Qb (𝓡 n) w.1,
            |mvfderiv (𝓡 n) (fun q ↦ B.representative (q, w.2)) w.1 v| ≤
              C * (F.metric T).cV w.1 v := by
  obtain ⟨N, b7c, hzN, fPW, C, hC, avZ⟩ :=
    akk.j2v p z hz
  obtain ⟨V, hVopen, hzV, _, K, hK, d7⟩ :=
    y08 (F := F) ko z hz
  refine ⟨N ∩ V, b7c.inter hVopen, ⟨hzN, hzV⟩,
    fun w hw ↦ fPW hw.1,
    ⟨Real.sqrt C * K, mul_nonneg (Real.sqrt_nonneg _) hK⟩, ⟨C, hC⟩, ?_⟩
  intro w hw
  obtain ⟨B, htime, awQ, _⟩ := avZ w hw.1
  refine ⟨B, htime, fun v ↦ ?_⟩
  calc
    _ ≤ Real.sqrt C * (F.metric (T - w.2)).cV w.1 v :=
      qdj awQ v
    _ ≤ Real.sqrt C * (K * (F.metric T).cV w.1 v) :=
      mul_le_mul_of_nonneg_left (d7 w hw.2 v) (Real.sqrt_nonneg _)
    _ = (Real.sqrt C * K) * (F.metric T).cV w.1 v := (mul_assoc _ _ _).symm
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def cCY (G : alj F T iE p)
    (τ : ℝ) (y : Qa ℝ (Fin n)) : M :=
  G.gamma ((2 * Real.sqrt τ)⁻¹ • apY (F.metric T) p y) τ
set_option backward.isDefEq.respectTransparency false in
theorem qet (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) (y : Qa ℝ (Fin n)) :
    Qi (𝓘(ℝ, ℝ)) (𝓡 n) (fun s ↦ cCY G s y) τ := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let Z := fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹ • apY (F.metric T) p y
  have hp := (qer (apY (F.metric T) p y) hτ).prodMk
    (hasDerivAt_id τ)
  have hp' : Qi (𝓘(ℝ, ℝ))
      ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (fun s ↦ (Z s, s)) τ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hp.differentiableAt.mdifferentiableAt
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (Z τ, τ) ∈ univ ×ˢ Ioo 0 iE from ⟨mem_univ _, hτ, hmax⟩))
  have hc := (hγ.mdifferentiableAt (by simp)).comp (f := fun s ↦ (Z s, s)) τ hp'
  exact hc
set_option backward.isDefEq.respectTransparency false in
theorem y4p (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (aev : ∀ Z : Qb (𝓡 n) p,
      jV (G.gamma Z) τ = G.toapa.aGm Z τ
        ((2 * τ)⁻¹ • Z)) (y : Qa ℝ (Fin n)) :
    jV (n := n) (fun s ↦ cCY G s y) τ = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let Z := fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹ • apY (F.metric T) p y
  let z := (Z τ, τ)
  let q := G.gamma z.1 z.2
  have hz : z ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have hp := (qer (apY (F.metric T) p y) hτ).prodMk
    (hasDerivAt_id τ)
  have hd := ((eXz G q z hz hq).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt (f := fun s ↦ (Z s, s)) τ hp
  have heval : fderiv ℝ (aY9 G q) z (-(2 * τ)⁻¹ • Z τ, 1) = 0 := by
    rw [show (-(2 * τ)⁻¹ • Z τ, (1 : ℝ)) =
      (-(2 * τ)⁻¹ • Z τ, 0) + (0, 1) by simp, map_add,
      f1R G q z hz hq,
      fpW G q z hz hq, aev]
    let L := (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q).continuousLinearMapAt ℝ q
    let D := G.toapa.aGm (Z τ) τ
    change (L.comp D) (-(2 * τ)⁻¹ • Z τ) + (L.comp D) ((2 * τ)⁻¹ • Z τ) = 0
    simp only [neg_smul, map_neg, neg_add_cancel]
  have hzero := (hd.congr_deriv heval).deriv
  have hγ := qet G hτ hmax y
  change fderiv ℝ ((extChartAt (𝓡 n) q) ∘ (fun s ↦ cCY G s y)) τ 1 = 0 at hzero
  rw [← mfderiv_eq_fderiv,
    mfderiv_comp (f := fun s ↦ cCY G s y) τ
      (mdifferentiableAt_extChartAt (I := 𝓡 n) hq) hγ] at hzero
  change (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) q)
    (jV (fun s ↦ cCY G s y) τ) = 0 at hzero
  rw [mfderiv_extChartAt_self] at hzero
  exact hzero
set_option backward.isDefEq.respectTransparency false in
theorem y4h
    (G : alj F T iE p) {b : ℝ} (hbmax : b ≤ iE)
    (e : Qy (𝓡 n) (𝓡 n) M (Qa ℝ (Fin n)) ∞)
    (aev : ∀ s ∈ Ioo 0 b, ∀ Z : Qb (𝓡 n) p,
      jV (G.gamma Z) s = G.toapa.aGm Z s
        ((2 * s)⁻¹ • Z))
    (y : Qa ℝ (Fin n)) {t c : ℝ} (ht : t ∈ Ioo 0 b) (hc : c ∈ Ioo 0 b) :
    cCY G t y = cCY G c y := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 b) :
      Qr (fun r ↦ e (cCY G r y)) 0 s := by
    have hγ := qet G hs.1 (hs.2.trans_le hbmax) y
    have he := (e.contMDiffAt (x := cCY G s y)).mdifferentiableAt (by simp)
    have hcomp := he.comp (f := fun r ↦ cCY G r y) s hγ
    apply hcomp.differentiableAt.hasDerivAt.congr_deriv
    change fderiv ℝ (e ∘ (fun r ↦ cCY G r y)) s 1 = 0
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp (f := fun r ↦ cCY G r y) s he hγ]
    change mfderiv (𝓡 n) (𝓡 n) e (cCY G s y)
      (jV (fun r ↦ cCY G r y) s) = 0
    rw [y4p G hs.1 (hs.2.trans_le hbmax) (aev s hs) y,
      map_zero]
  apply e.injective
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 b).isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) ht hc
end PoincareMT.abG
end
section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T b : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem qdy
    (ko : Icc (T - b) T ⊆ J) (q : M) (v w : Qb (𝓡 n) q) :
    Qj (fun s : ℝ ↦ (F.metric (T - s)).inner q v w) (Icc 0 b) := by
  intro s hs
  have htime : T - s ∈ J := ko ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hm := F.smooth.continuousOn (T - s, q) ⟨htime, mem_univ q⟩
  rw [continuousWithinAt_hom_bundle] at hm
  have hc : Qo
      (fun z : ℝ × M ↦ inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun y ↦ Qb (𝓡 n) y →L[ℝ] ℝ)
        q z.2 q z.2 ((F.metric z.1).inner z.2))
      (J ×ˢ univ) (T - s, q) := hm.2
  have jU : Qo (fun r : ℝ ↦ cn6 F T q (q, r))
      (Icc 0 b) s := by
    apply hc.comp (x := s)
      ((continuousAt_const.sub continuousAt_id).prodMk continuousAt_const).continuousWithinAt
    intro r hr
    change (T - r, q) ∈ J ×ˢ univ
    exact ⟨ko ⟨by linarith [hr.2], by linarith [hr.1]⟩, mem_univ _⟩
  let L := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) q).continuousLinearMapAt ℝ q
  have heval := (jU.clm_apply (continuousWithinAt_const (b := L v))).clm_apply
    (continuousWithinAt_const (b := L w))
  have heq : (fun r : ℝ ↦ cn6 F T q (q, r) (L v) (L w)) =
      (fun r ↦ (F.metric (T - r)).inner q v w) := by
    funext r
    exact eei q (q, r) (mem_chart_source _ _) v w
  rwa [heq] at heval
theorem y4f
    (hb : 0 < b) (ko : Icc (T - b) T ⊆ J)
    (e : Qy (𝓡 n) (𝓡 n) M (Qa ℝ (Fin n)) ∞)
    (heq : ∀ s ∈ Ioo 0 b, ∀ q : M, ∀ v w : Qb (𝓡 n) q,
      (F.metric (T - s)).inner q v w =
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) e q v) (mfderiv (𝓡 n) (𝓡 n) e q w)) :
    iEZ F (Icc (T - b) T) := by
  refine ⟨e, ?_⟩
  intro t ht q v w
  have hopen : EqOn (fun s : ℝ ↦ (F.metric (T - s)).inner q v w)
      (fun _ ↦ inner ℝ (mfderiv (𝓡 n) (𝓡 n) e q v) (mfderiv (𝓡 n) (𝓡 n) e q w))
      (Ioo 0 b) := fun s hs ↦ heq s hs q v w
  have hclosed := hopen.of_subset_closure (qdy ko q v w)
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hb.ne])
  have htime : T - t ∈ Icc 0 b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using hclosed htime
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qs M] [Qz M] [T3Space M]
structure dRc {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) where
  dVC : ∀ p : M, Nonempty (fpl F T iE p)
  mcK : ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
    ∀ φ : M → ℝ, Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ φ → HasCompactSupport φ →
      (∀ q : M, 0 ≤ φ q) →
      MeasureTheory.Integrable (f1J F T p τ φ)
          (m7 (F.metric (T - τ))) ∧
      MeasureTheory.Integrable (dVD F T p τ φ)
          (m7 (F.metric (T - τ))) ∧
      0 ≤ ∫ q, f1J F T p τ φ q
        ∂m7 (F.metric (T - τ)) ∧
      (∫ q, dVD F T p τ φ q
        ∂m7 (F.metric (T - τ))) ≤ 0
  idu : ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
    ∃ q : M, (∀ q' : M, aat F T p q τ ≤ aat F T p q' τ) ∧
      aat F T p q τ ≤ (n : ℝ) / 2
  fgn : ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
    MeasureTheory.Integrable (cbp F T p τ)
      (m7 (F.metric (T - τ)))
  inm : ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
    0 < bjB F T p τ ∧ bjB F T p τ ≤ bFY n
  monotone : ∀ p : M, AntitoneOn (bjB F T p) (Set.Ioo 0 iE)
  lxV : ∀ p : M,
    Filter.Tendsto (bjB F T p) (𝓝[>] (0 : ℝ)) (𝓝 (bFY n))
  yZW : ∀ p : M, ∀ A : Set (M × ℝ),
    j2s F T iE p A →
    AntitoneOn (fun τ ↦ gzz F T p τ {q | (q, τ) ∈ A}) (Set.Ioo 0 iE)
  qcX : ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
    bjB F T p τ = bFY n →
    iEZ F (Set.Icc (T - τ) T)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qs M] [Qz M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qt M]
def a9p (g : RiemannianMetric n M)
    (D : aO g) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ p : M, ∀ r : ℝ, 0 < r →
    (∀ q ∈ g.ball p r, |D.iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 g (g.ball p r)
def aC7 (g : RiemannianMetric n M)
    (D : aO g) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : M, ∀ u v : Qb (𝓡 n) x,
    g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
      D.oH x u v = c
structure akq (n : ℕ) (M : Type u)
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qs M] [Qz M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qt M] where
  metric : RiemannianMetric n M
  connection : aO metric
  dimension : n = 2 ∨ n = 3
  complete : mC metric
  a6N : ∃ x : M, connection.iQ x ≠ 0
  cUe : ∀ x : M,
    aO.aaO connection x
  a72 : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
    |connection.iQ x| ≤ K
  kappa : ℝ
  aqS : 0 < kappa
  dFW : a9p metric connection kappa
  potential : M → ℝ
  b2G : Qn (𝓡 n) 𝓘(ℝ, ℝ) 2 potential
  bMT : ∀ x : M, ∀ u v : Qb (𝓡 n) x,
    connection.e4 x u v + connection.k8 potential x u v =
      (1 / 2 : ℝ) * metric.inner x u v
structure bDC {n : ℕ} {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (h : RiemannianMetric n M) (scale : ℝ) where
  map : Qy (𝓡 n) (𝓡 n) M M ∞
  inner_eq : ∀ x : M, ∀ u v : Qb (𝓡 n) x,
    h.inner x u v = scale * g.inner (map x)
      (mfderiv (𝓡 n) (𝓡 n) map x u)
      (mfderiv (𝓡 n) (𝓡 n) map x v)
structure apL {n : ℕ} {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qs M] [Qz M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qt M]
    (S : akq n M) where
  flow : bY n M (Set.Iio 0)
  drH : flow.metric (-1) = S.metric
  ccu : ∀ t : ℝ, t < 0 →
    Nonempty (bDC S.metric (flow.metric t) |t|)
structure cig {n : ℕ} {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qs M] [Qz M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qt M]
    {S : akq n M}
    (G : apL S) where
  compact : CompactSpace M
  gKY : ∀ t : ℝ, t < 0 →
    aC7 (G.flow.metric t) (G.flow.connection t)
end PoincareMT
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Q" => E →L[ℝ] ℝ
local notation "T" => E →L[ℝ] Q
theorem zfy
    {Ω : Set E} {f : ℕ → E → ℝ}
    {A : ℕ → E → Q →L[ℝ] T} {B : ℕ → E → T}
    (hf : a2s Ω f)
    (hA : a2s Ω A) (hB : a2s Ω B)
    (aUl : ax4 Ω A)
    (a34 : ax4 Ω B)
    (hzero : ∀ K : Set E, Qm K → K ⊆ Ω →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖f k x‖ ≤ C)
    (hone : ∀ K : Set E, Qm K → K ⊆ Ω →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖fderiv ℝ (f k) x‖ ≤ C)
    (hrec : ∀ K : Set E, Qm K → K ⊆ Ω →
      ∀ᶠ k in atTop, ∀ x ∈ K,
        fderiv ℝ (fderiv ℝ (f k)) =ᶠ[𝓝 x]
          fun y => A k y (fderiv ℝ (f k) y) + B k y) :
    ax4 Ω f := by
  classical
  intro K hK hKΩ m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | (_ | m)
    · simpa only [norm_iteratedFDeriv_zero] using hzero K hK hKΩ
    · simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using
        hone K hK hKΩ
    · choose a ha using fun i : Fin (m + 1) => aUl K hK hKΩ i
      choose d hd using fun i : Fin (m + 1) => ih (i + 1) (by omega)
      obtain ⟨b, hb⟩ := a34 K hK hKΩ m
      let ev : (Q →L[ℝ] T) →L[ℝ] Q →L[ℝ] T := (ContinuousLinearMap.apply ℝ T).flip
      refine ⟨‖ev‖ * ∑ i : Fin (m + 1),
          (m.choose i : ℝ) * |a i| * |d ⟨m - i, by omega⟩| + b, ?_⟩
      have hAs : ∀ᶠ k in atTop, ∀ i : Fin (m + 1), ∀ x ∈ K,
          ‖iteratedFDeriv ℝ i (A k) x‖ ≤ a i := eventually_all.mpr ha
      have hds : ∀ᶠ k in atTop, ∀ i : Fin (m + 1), ∀ x ∈ K,
          ‖iteratedFDeriv ℝ (i + 1) (f k) x‖ ≤ d i := eventually_all.mpr hd
      filter_upwards [hf K hK hKΩ, hA K hK hKΩ, hB K hK hKΩ,
        hAs, hds, hb, hrec K hK hKΩ] with k hkf hkA hkB hka hkd hkb zfz
      obtain ⟨Uf, hUf, zfA, hfk⟩ := hkf
      obtain ⟨UA, hUA, zfB, hAk⟩ := hkA
      obtain ⟨UB, hUB, zfC, hBk⟩ := hkB
      let U := Uf ∩ UA ∩ UB
      have hU : IsOpen U := (hUf.inter hUA).inter hUB
      have hKsub : K ⊆ U := fun x hx => ⟨⟨zfA hx, zfB hx⟩, zfC hx⟩
      have hfu : Qu ℝ ∞ (f k) U := hfk.mono (fun _ hx => hx.1.1)
      have hAu : Qu ℝ ∞ (A k) U := hAk.mono (fun _ hx => hx.1.2)
      have hBu : Qu ℝ ∞ (B k) U := hBk.mono (fun _ hx => hx.2)
      have hdu : Qu ℝ ∞ (fderiv ℝ (f k)) U :=
        hfu.fderiv_of_isOpen hU (by simp)
      intro x hx
      have hxU := hKsub hx
      have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have heq := ((zfz x hx).iteratedFDeriv ℝ m).eq_of_nhds
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, heq]
      change ‖iteratedFDeriv ℝ m ((fun y => A k y (fderiv ℝ (f k) y)) + B k) x‖ ≤ _
      rw [iteratedFDeriv_add_apply
          (((hAu.clm_apply hdu).contDiffAt (hU.mem_nhds hxU)).of_le hm)
          ((hBu.contDiffAt (hU.mem_nhds hxU)).of_le hm)]
      apply (norm_add_le _ _).trans
      apply add_le_add _ (hkb x hx)
      have hp := ev.norm_iteratedFDerivWithin_le_of_bilinear hAu hdu hU.uniqueDiffOn hxU hm
      simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at hp
      apply hp.trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg ev)
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_le_sum
      intro i hi
      have hAi := (hka i x hx).trans (le_abs_self _)
      have hdi := (hkd ⟨m - i, by omega⟩ x hx).trans (le_abs_self _)
      rw [norm_iteratedFDeriv_fderiv]
      gcongr
end Poincare.Analysis.Calculus
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
structure eRb (F : bY n M (Icc a b)) (f : M → ℝ) where
  field : ∀ x : M, Qb (𝓡 n) x
  terminal : ∀ x, field x = (F.connection b).gradient f x
  parallel : ∀ t ∈ Ico a b, ∀ x : M, ∀ u : Qb (𝓡 n) x,
    (F.connection t).connection field x u = 0
  e4_null : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
    (F.connection t).e4 x (field x) v = 0
theorem vLw
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt)
    (X : (x : M) → Qb (𝓡 n) x)
    (hX : Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X))
    (aum : ∀ x : M, D.connection X x = 0)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.curvature x u v (X x) = 0 := by
  obtain ⟨U, hU, hx, biN⟩ := kIE (n := n) x
  let E := Qa ℝ (Fin n)
  let A : (y : M) → Qb (𝓡 n) y := FiberBundle.extend E u
  let B : (y : M) → Qb (𝓡 n) y := FiberBundle.extend E v
  have hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% A) U := biN u
  have hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% B) U := biN v
  have kq := hD.2.2.2.2 U hU A B X hA hB hX.contMDiffOn x hx
  have hA0 : (fun y => D.connection X y (A y)) = 0 := by
    funext y
    rw [aum y]
    simp
  have hB0 : (fun y => D.connection X y (B y)) = 0 := by
    funext y
    rw [aum y]
    simp
  have hzero : D.abO A B X x = 0 := by
    unfold aO.abO
    rw [hA0, hB0, aum x]
    simp
  have hpoint : D.curvature x u v (X x) = 0 := by
    have := kq.symm ▸ hzero
    simpa [A, B] using this
  exact hpoint
theorem lx7
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt)
    (X : (x : M) → Qb (𝓡 n) x)
    (hX : Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X))
    (aum : ∀ x : M, D.connection X x = 0)
    (x : M) (v : Qb (𝓡 n) x) :
    D.e4 x (X x) v = 0 := by
  let basis := g.orthonormalBasis x
  rw [aO.e4]
  apply Finset.sum_eq_zero
  intro i hi
  have hpair := hD.2.2.2.1 x (X x) (basis i) v (basis i)
  have hlast := hD.2.2.2.1 x v (basis i) (X x) (basis i)
  rw [hpair.2.1, hlast.1]
  have kq := vLw D hD X hX aum x v (basis i)
  simp [aO.jW, kq]
def eRb.vLx
    (hC : ai0.{u})
    (F : bY n M (Icc a b)) (f : M → ℝ)
    (field : ∀ x : M, Qb (𝓡 n) x)
    (terminal : ∀ x, field x = (F.connection b).gradient f x)
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hzero : RiemannianMetric.aIC (F.connection b) f)
    (aaL : Qn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% field))
    (aum : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u : Qb (𝓡 n) x, (F.connection t).connection field x u = 0) :
    eRb F f := by
  have yP : field = (F.connection b).gradient f := funext terminal
  have vLy : ∀ t ∈ Icc a b, ∀ x : M,
      ∀ u : Qb (𝓡 n) x, (F.connection t).connection field x u = 0 := by
    intro t ht x u
    by_cases htb : t = b
    · subst t
      rw [yP]
      exact RiemannianMetric.fEU hf hzero x u
    · exact aum t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩ x u
  refine
    { field := field
      terminal := terminal
      parallel := ?_
      e4_null := ?_ }
  · intro t ht x u
    exact aum t ht x u
  · intro t ht x v
    have hD := hC.acO n M (F.metric t) (F.connection t)
    have hpar : ∀ y : M, (F.connection t).connection field y = 0 := by
      intro y
      ext u
      exact vLy t ht y u
    exact lx7 (F.connection t) hD field aaL hpar x v
namespace eRb
theorem o2M
    {F : bY n M (Icc a b)} {f : M → ℝ}
    (h : eRb F f) (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) (x : M) (v : Qb (𝓡 n) x) :
    (F.metric t).inner x (h.field x) v =
      (F.metric b).inner x (h.field x) v := by
  let q : ℝ → ℝ := fun s => (F.metric s).inner x (h.field x) v
  have hderiv : ∀ s ∈ Icc a b, Qv q 0 (Icc a b) s := by
    intro s hs
    have an1 := F.equation s hs x (h.field x) v
    simpa only [q, h.e4_null s hs x v, mul_zero] using an1
  have hdiff : DifferentiableOn ℝ q (Icc a b) := by
    intro s hs
    exact (hderiv s hs).differentiableWithinAt
  have hzero : ∀ s ∈ Ico a b, derivWithin q (Icc a b) s = 0 := by
    intro s hs
    exact (hderiv s ⟨hs.1, hs.2.le⟩).derivWithin
      (uniqueDiffOn_Icc hab s ⟨hs.1, hs.2.le⟩)
  exact (constant_of_derivWithin_zero hdiff hzero t ht).trans
    (constant_of_derivWithin_zero hdiff hzero b ⟨hab.le, le_rfl⟩).symm
end eRb
theorem vLz
    [T3Space M]
    (hab : a < b) (F : bY n M (Icc a b))
    (_hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (_hcurv : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (_hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).iQ x ≤ K)
    (f : M → ℝ) (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : RiemannianMetric.aJ6 (F.connection b) f)
    (hzero : RiemannianMetric.aIC (F.connection b) f)
    (aaL : eRb F f) :
    ∀ t ∈ Icc a b,
      (F.connection t).gradient f = (F.connection b).gradient f ∧
        RiemannianMetric.aJ6 (F.connection t) f ∧
          RiemannianMetric.aIC (F.connection t) f := by
  intro t ht
  have ays (s : ℝ) (hs : s ∈ Icc a b) (x : M)
      (v : Qb (𝓡 n) x) :
      (F.metric s).inner x (aaL.field x) v =
        mvfderiv (𝓡 n) f x v := by
    calc
      (F.metric s).inner x (aaL.field x) v =
          (F.metric b).inner x (aaL.field x) v :=
        eRb.o2M aaL hab hs x v
      _ = (F.metric b).inner x ((F.connection b).gradient f x) v := by
        rw [aaL.terminal]
      _ = mvfderiv (𝓡 n) f x v := (F.metric b).aha f x v
  have oR (s : ℝ) (hs : s ∈ Icc a b) :
      (F.connection s).gradient f = aaL.field := by
    funext x
    apply (F.metric s).akx x |>.injective
    ext v
    rw [(F.connection s).c7j]
    exact ((F.metric s).aha f x v).trans (ays s hs x v).symm
  have lx8 : (F.connection t).gradient f = (F.connection b).gradient f := by
    exact (oR t ht).trans (oR b ⟨hab.le, le_rfl⟩).symm
  refine ⟨lx8, ?_, ?_⟩
  · intro x
    calc
      (F.metric t).inner x ((F.connection t).gradient f x)
          ((F.connection t).gradient f x) =
          (F.metric t).inner x (aaL.field x) (aaL.field x) := by
            rw [oR t ht]
      _ = (F.metric b).inner x (aaL.field x) (aaL.field x) :=
        eRb.o2M aaL hab ht x (aaL.field x)
      _ = (F.metric b).inner x ((F.connection b).gradient f x)
          ((F.connection b).gradient f x) := by
            rw [aaL.terminal]
      _ = 1 := hunit x
  · by_cases htb : t = b
    · subst t
      exact hzero
    · have bLf : t ∈ Ico a b := ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
      intro x u v
      rw [(F.connection t).aHf (hf x), oR t ht,
        aaL.parallel t bLf x u]
      simp
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.bY.Splitting
private lemma dSo
    {E G : Type*} [Qk E] [Ql ℝ E]
    [Qk G] [Ql ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, DifferentiableWithinAt ℝ (fun s => f s v) S t) :
    DifferentiableWithinAt ℝ f S t := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt t
    (differentiableWithinAt_pi.mpr fun i => hf _)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def cmG (F : bY n M (Icc a b)) (x : M) (t : ℝ) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  (-(1 / 2 : ℝ)) • derivWithin (fun s => (F.metric s).inner x) (Icc a b) t
private theorem o2T (F : bY n M (Icc a b))
    (x : M) {t : ℝ} (ht : t ∈ Icc a b) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric b).toRiemannianMetric⟩
    Qv (fun s => (F.metric s).inner x)
      ((-2 : ℝ) • cmG F x t) (Icc a b) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  have hd : DifferentiableWithinAt ℝ (fun s => (F.metric s).inner x) (Icc a b) t :=
    dSo fun v =>
      dSo fun w => (F.equation t ht x v w).differentiableWithinAt
  simpa only [cmG, smul_smul, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num,
    one_smul] using hd.hasDerivWithinAt
theorem fQV (hab : a < b) (F : bY n M (Icc a b))
    (x : M) {t : ℝ} (ht : t ∈ Icc a b) (v w : Qb (𝓡 n) x) :
    cmG F x t v w = (F.connection t).e4 x v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  have hd := ((o2T F x ht).clm_apply
    (hasDerivWithinAt_const t (Icc a b) v)).clm_apply
      (hasDerivWithinAt_const t (Icc a b) w)
  have heq := (uniqueDiffOn_Icc hab t ht).eq_deriv (Icc a b) hd (F.equation t ht x v w)
  simp only [smul_apply, map_zero, smul_eq_mul, add_zero] at heq
  linarith
noncomputable def bC2
    (F : bY n M (Icc a b)) (x : M) (t : ℝ) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  ((F.metric t).inner x).inverse.comp (cmG F x t)
theorem gAK (hab : a < b)
    (F : bY n M (Icc a b)) (x : M) {t : ℝ} (ht : t ∈ Icc a b)
    (v w : Qb (𝓡 n) x) :
    (F.metric t).inner x (bC2 F x t v) w =
      (F.connection t).e4 x v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  change (F.metric t).inner x (((F.metric t).inner x).inverse (cmG F x t v)) w = _
  rw [((F.metric t).akx x).self_apply_inverse]
  exact fQV hab F x ht v w
theorem o2U (hab : a < b)
    (F : bY n M (Icc a b)) (x : M) {t : ℝ} (ht : t ∈ Icc a b)
    (v : Qb (𝓡 n) x) :
    bC2 F x t v = bEC (F.connection t) x v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let e := (F.metric t).orthonormalBasis x
  change bC2 F x t v = ∑ i, (F.connection t).e4 x v (e i) • e i
  conv_lhs => rw [← e.sum_repr (bC2 F x t v)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  exact gAK hab F x ht v (e i)
private theorem vLQ (hC : ai0.{u})
    (hab : a < b) (F : bY n M (Icc a b)) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric b).toRiemannianMetric⟩
    Qj (bC2 F x) (Icc a b) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  have hg : Qj (fun s => (F.metric s).inner x) (Icc a b) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    exact fun w t ht => (F.equation t ht x v w).continuousWithinAt
  have hr : Qj (cmG F x) (Icc a b) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    apply ContinuousOn.congr (fun t ht =>
      (hC.e4_evolution n M (Icc a b) F t ht x v w).continuousWithinAt)
    exact fun t ht => fQV hab F x ht v w
  intro t ht
  exact ((((F.metric t).akx x).contDiffAt_map_inverse
    (n := ∞)).continuousAt.comp_continuousWithinAt
      (f := fun s => (F.metric s).inner x) (hg t ht)).clm_comp (hr t ht)
theorem o2J
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b)) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric b).toRiemannianMetric⟩
    ∃ U : ℝ → Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
      U b = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, ∀ v,
        Qv (fun s => U s v)
          (bEC (F.connection t) x (U t v)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ v w,
        (F.metric t).inner x (U t v) (U t w) = (F.metric b).inner x v w) ∧
      (∀ t ∈ Icc a b, (U t).IsInvertible) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qk (Qb (𝓡 n) x) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qk (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  let A := bC2 F x
  have hAc : Qj A (Icc a b) := vLQ hC hab F x
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hK' : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K' := by
    intro t ht
    exact_mod_cast (hK t ht).trans (le_max_left K 0)
  let V := Frame.dCL A hab.le hAc hK'
  have hVa : V a = ContinuousLinearMap.id ℝ _ := Frame.o2V A _ _ _
  have hVd : ∀ t ∈ Icc a b,
      Qv V ((A t).comp (V t)) (Icc a b) t :=
    fun t ht => Frame.o2W A hab.le hAc hK' ht
  have hpair : ∀ t ∈ Icc a b, ∀ v w,
      (F.metric t).inner x (V t v) (V t w) = (F.metric a).inner x v w := by
    intro t ht v w
    let q : ℝ → ℝ := fun s => (F.metric s).inner x (V s v) (V s w)
    have hd : ∀ s ∈ Icc a b, Qv q 0 (Icc a b) s := by
      intro s hs
      have hv := (hVd s hs).clm_apply (hasDerivWithinAt_const s (Icc a b) v)
      have hw := (hVd s hs).clm_apply (hasDerivWithinAt_const s (Icc a b) w)
      have hh := ((o2T F x hs).clm_apply hv).clm_apply hw
      apply hh.congr_deriv
      simp only [smul_apply, add_apply, map_zero, add_zero, ContinuousLinearMap.comp_apply,
        smul_eq_mul]
      rw [fQV hab F x hs, gAK hab F x hs]
      rw [(F.metric s).symm x (V s v) (A s (V s w)),
        gAK hab F x hs]
      have hsymm := ((hC.acO n M (F.metric s) (F.connection s)).2.2.2.1
        x (V s v) (V s w) (V s v) (V s w)).2.2.2
      linarith
    have hc := constant_of_derivWithin_zero
      (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin
        (uniqueDiffOn_Icc hab s ⟨hs.1, hs.2.le⟩)) t ht
    simpa only [q, hVa, ContinuousLinearMap.id_apply] using hc
  have hinv : ∀ t ∈ Icc a b, (V t).IsInvertible := by
    intro t ht
    let e := (LinearEquiv.ofBijective (V t).toLinearMap
      (Frame.o2X A hab.le hAc hK' ht)).toContinuousLinearEquiv
    exact ContinuousLinearMap.isInvertible_equiv (f := e)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let U := fun t => (V t).comp (V b).inverse
  have hUb : U b = ContinuousLinearMap.id ℝ _ := by
    ext v
    exact (hinv b hb).self_apply_inverse v
  refine ⟨U, hUb, ?_, ?_, ?_⟩
  · intro t ht v
    have hd := (hVd t ht).clm_apply
      (hasDerivWithinAt_const t (Icc a b) ((V b).inverse v))
    simpa only [U, A, ContinuousLinearMap.comp_apply, map_zero, add_zero,
      o2U hab F x ht] using hd
  · intro t ht v w
    have ht' := hpair t ht ((V b).inverse v) ((V b).inverse w)
    have hb' := hpair b hb ((V b).inverse v) ((V b).inverse w)
    rw [(hinv b hb).self_apply_inverse, (hinv b hb).self_apply_inverse] at hb'
    exact ht'.trans hb'.symm
  · intro t ht
    exact (hinv t ht).comp (hinv b hb).inverse
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem xt9
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J)
    (t : J) {K : Set M} (hK : Qm K)
    (mo : ∀ x ∈ K, 0 < (F.connection t.val).aF x) (p : ℝ) :
    Jc (fun s : J => sSup (range (fun x : K =>
      (F.connection s.val).aF x.val ^ p))) t ∧
    Jc (fun s : J => sInf (range (fun x : K =>
      (F.connection s.val).aF x.val ^ p))) t := by
  have hscalar : Ja (fun z : J × M =>
      (F.connection z.1.val).aF z.2) := by
    have hmap : Continuous (fun z : J × M => (z.1.val, z.2)) := by fun_prop
    have h := (hC.azp 3 M J F).continuousOn.comp_continuous hmap
      (fun z => ⟨z.1.property, mem_univ z.2⟩)
    exact h
  have sO : Ja (F.connection t.val).aF := by
    have h := hscalar.comp (continuous_const.prodMk continuous_id :
      Ja (fun x : M => (t, x)))
    exact h
  obtain ⟨m, hm, hfloor⟩ := hK.exists_forall_le' sO.continuousOn mo
  let G : J → M → ℝ := fun s x =>
    (max (m / 2) ((F.connection s.val).aF x)) ^ p
  have hG : Ja (Function.uncurry G) :=
    (continuous_const.max hscalar).rpow_const (fun z =>
      Or.inl (ne_of_gt ((half_pos hm).trans_le (le_max_left _ _))))
  have aap : ∀ᶠ s : J in 𝓝 t, ∀ x ∈ K,
      G s x = (F.connection s.val).aF x ^ p := by
    filter_upwards [lXa hC F hK t (half_pos hm)]
      with s hs
    intro x hx
    have hbound : m / 2 < (F.connection s.val).aF x := by
      have hdiff := (abs_lt.mp (hs x hx)).1
      linarith [hfloor x hx]
    dsimp only [G]
    rw [max_eq_right hbound.le]
  have hsup : Ja (fun s : J => sSup (range (fun x : K => G s x.val))) := by
    simpa only [image_eq_range] using hK.continuous_sSup hG
  have hinf : Ja (fun s : J => sInf (range (fun x : K => G s x.val))) := by
    simpa only [image_eq_range] using hK.continuous_sInf hG
  constructor
  · apply hsup.continuousAt.congr_of_eventuallyEq
    filter_upwards [aap] with s hs
    congr 2
    funext x
    exact (hs x.val x.property).symm
  · apply hinf.continuousAt.congr_of_eventuallyEq
    filter_upwards [aap] with s hs
    congr 2
    funext x
    exact (hs x.val x.property).symm
end PoincareMT.Proofs.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T tau theta : ℝ}
def jU9 (path : adA F T 0 tau)
    (lX : 0 < theta) (hle : theta ≤ tau) : adA F T 0 theta where
  curve := path.curve
  nonnegative := le_rfl
  ordered := lX
  bhj := path.bhj
  agF := fun s hs => path.agF s ⟨hs.1, hs.2.trans hle⟩
  continuous := path.continuous.mono (Icc_subset_Icc le_rfl hle)
  regular := path.regular.mono (Ioo_subset_Ioo le_rfl hle)
  a1G := path.a1G.mono_set (by
    rw [uIcc_of_le lX.le, uIcc_of_le path.ordered.le]
    exact Icc_subset_Icc le_rfl hle)
theorem pNA (path : adA F T 0 tau)
    (hscalar : ∀ s ∈ J, ∀ x : M, 0 ≤ (F.connection s).aF x)
    {s : ℝ} (hs : s ∈ Icc 0 tau) : 0 ≤ aBX F T path.curve s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s)).toRiemannianMetric⟩
  have aOh : 0 ≤ (F.metric (T - s)).inner (path.curve s)
      (jV (n := n) path.curve s) (jV (n := n) path.curve s) := by
    change 0 ≤ inner ℝ (jV (n := n) path.curve s)
      (jV (n := n) path.curve s)
    exact real_inner_self_nonneg
  exact mul_nonneg (Real.sqrt_nonneg s)
    (add_nonneg (hscalar (T - s) (path.agF s hs) (path.curve s)) aOh)
theorem pNy (path : adA F T 0 tau)
    (lX : 0 < theta) (hle : theta ≤ tau)
    (hscalar : ∀ s ∈ J, ∀ x : M, 0 ≤ (F.connection s).aF x) :
    ag4 F T 0 theta (jU9 path lX hle).curve ≤
      ag4 F T 0 tau path.curve := by
  apply intervalIntegral.integral_mono_interval le_rfl lX.le hle
    ?_ path.a1G
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun s hs =>
    pNA path hscalar ⟨hs.1.le, hs.2⟩)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qc C.limit.carrier.carrier :=
  C.limit.carrier.topologicalSpace
local instance : Qe (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier :=
  C.limit.carrier.isManifold
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xMQ
    (q : C.limit.rS.carrier) (j r : ℕ)
    (K : Set (ℝ × E)) (hK : Qm K)
    (hdom : K ⊆ {z | z ∈ aXr C.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ C.exhaustion.space j})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-C.exhaustion.time k) 0 ×ˢ
        (extChartAt (𝓡 3) q).target ∧
      ∀ a b : Fin 3, ∀ z ∈ K,
        ‖(iteratedFDerivWithin ℝ r
            (azQ (C.embedding k) q a b)
            (Icc (-C.exhaustion.time k) 0 ×ˢ
              (extChartAt (𝓡 3) q).target) z).compContinuousLinearMap
              (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E) -
          (iteratedFDerivWithin ℝ r
            (d5.ahT C.limit.carrier q
              (fun t x v w => (C.limit.flow.metric t).inner x v w) a b)
            (aXr C.limit q) z).compContinuousLinearMap
              (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)‖ < epsilon := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ)
    (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  obtain ⟨N, hjN, hN⟩ := C.aWC q j r K hK hdom
    epsilon hepsilon
  refine ⟨N, hjN, fun k hk => ⟨(hN k hk).1, ?_⟩⟩
  intro a b z hz
  have hcomp := (hN k hk).2 a b z hz
  let Dk := iteratedFDerivWithin ℝ r
    (azQ (C.embedding k) q a b)
    (Icc (-C.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) z
  let D0 := iteratedFDerivWithin ℝ r
    (d5.ahT C.limit.carrier q
      (fun t x v w => (C.limit.flow.metric t).inner x v w) a b)
    (aXr C.limit q) z
  change ‖P (Dk - D0)‖ < epsilon
  exact ((Dk - D0).norm_compContinuous_linearIsometry_le
    (fun _ : Fin r => LinearIsometry.inr ℝ ℝ E)).trans_lt
    (by simpa only [Dk, D0] using hcomp)
end PoincareMT.je
end
section
open MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
noncomputable def ew7 (epsilon age : ℝ) : ℝ :=
  min 1 (Real.sqrt (age / 2) / epsilon)
theorem lX7 {epsilon age : ℝ}
    (hepsilon : 0 < epsilon) (aoM : 0 < age) :
    0 < ew7 epsilon age ∧ ew7 epsilon age ≤ 1 := by
  exact ⟨lt_min (by norm_num)
    (div_pos (Real.sqrt_pos.mpr (half_pos aoM)) hepsilon), min_le_left _ _⟩
theorem xxN {epsilon age r : ℝ}
    (hepsilon : 0 < epsilon) (aoM : 0 < age) (hr : 0 < r) (hle : r ≤ epsilon) :
    (ew7 epsilon age * r) ^ 2 ≤ age / 2 := by
  have lX := lX7 hepsilon aoM
  have jg : ew7 epsilon age * epsilon ≤ Real.sqrt (age / 2) :=
    (le_div_iff₀ hepsilon).mp (min_le_right _ _)
  have hbound : ew7 epsilon age * r ≤ Real.sqrt (age / 2) :=
    (mul_le_mul_of_nonneg_left hle lX.1.le).trans jg
  exact (pow_le_pow_left₀ (mul_nonneg lX.1.le hr.le) hbound 2).trans_eq
    (Real.sq_sqrt (half_pos aoM).le)
theorem xxO {epsilon age kappa : ℝ}
    (hepsilon : 0 < epsilon) (aoM : 0 < age) (aaS : 0 < kappa) :
    0 < kappa * ew7 epsilon age ^ 3 :=
  mul_pos aaS (pow_pos (lX7 hepsilon aoM).1 3)
theorem pIu
    {M : Type u} [Qc M] [Qs M] [Qz M] [T3Space M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (x : M) {theta r kappa : ℝ}
    (hr : 0 ≤ r) (lX : theta ≤ 1)
    (z9 : ENNReal.ofReal (kappa * (theta * r) ^ 3) ≤
      m7 g (g.ball x (theta * r))) :
    ENNReal.ofReal ((kappa * theta ^ 3) * r ^ 3) ≤
      m7 g (g.ball x r) := by
  rw [mul_pow, ← mul_assoc] at z9
  apply z9.trans
  apply measure_mono
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hr lX))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
theorem xrL
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {N : Type v} [Qc N]
    [Qe (Qa ℝ (Fin 3)) N] [Qf (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {f : M → N} {γ : ℝ → M}
    (hγ : Qn (𝓘(ℝ, ℝ)) (𝓡 3) 1 γ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, Qh (𝓡 3) (𝓡 3) ∞ f (γ t))
    (afR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qb (𝓡 3) (γ t),
      h.inner (f (γ t)) (mfderiv (𝓡 3) (𝓡 3) f (γ t) v)
        (mfderiv (𝓡 3) (𝓡 3) f (γ t) v) ≤ 4 * g.inner (γ t) v v) :
    h.pathELength (f ∘ γ) 0 1 ≤ 2 * g.pathELength γ 0 1 := by
  have oM : ∀ t ∈ Icc (0 : ℝ) 1,
      h.cV (f (γ t)) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) (f ∘ γ) t 1) ≤
        2 * g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1) := by
    intro t ht
    have hchain := mfderiv_comp_apply t ((hf t ht).mdifferentiableAt (by simp))
      (hγ.mdifferentiable (by simp) t) (1 : ℝ)
    change Real.sqrt _ ≤ 2 * Real.sqrt _
    rw [hchain]
    calc
      _ ≤ Real.sqrt (4 * g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1)) := Real.sqrt_le_sqrt (afR t ht _)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [RiemannianMetric.aUb,
    RiemannianMetric.aUb]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
        (2 * g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) γ t 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ENNReal.ofReal_le_ofReal (oM t ht)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul']
      · norm_num
      · exact ENNReal.ofReal_ne_top
theorem xrM
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {N : ℕ → Type v} [∀ k, Qc (N k)]
    [∀ k, Qe (Qa ℝ (Fin 3)) (N k)]
    [∀ k, Qf (𝓡 3) ∞ (N k)]
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (N k))
    (E : ℕ → Set M) (hE : ∀ k, IsOpen (E k)) (hmono : Monotone E)
    (hcover : (⋃ k, E k) = univ) (f : ∀ k, M → N k)
    (hf : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (E k))
    (afR : ∀ K : Set M, Qm K → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
        (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x v) ≤ 4 * g.inner x v v)
    {p x : M} {A : ℝ} (hx : x ∈ g.ball p A) :
    ∀ᶠ k in atTop, f k x ∈ (h k).ball (f k p) (2 * A) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 3) p x < ENNReal.ofReal A at hx
  obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hx
      (zero_lt_one : (0 : ℝ) < 1)
  have hK : Qm (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hγ.continuous
  obtain ⟨j, hj⟩ := hK.elim_directed_cover E hE
    (by rw [hcover]; exact subset_univ _) hmono.directed_le
  filter_upwards [afR _ hK, eventually_ge_atTop j] with k hk hjk
  have hfγ : ∀ t ∈ Icc (0 : ℝ) 1, Qh (𝓡 3) (𝓡 3) ∞ (f k) (γ t) :=
    fun t ht => (hf k ⟨γ t, hmono hjk (hj (mem_image_of_mem γ ht))⟩).contMDiffAt
  have hη : Qd (𝓘(ℝ, ℝ)) (𝓡 3) 1 (f k ∘ γ) (Icc 0 1) := by
    intro t ht
    exact ((hfγ t ht).of_le (by simp) |>.comp t hγ.contMDiffAt).contMDiffWithinAt
  have hdist : (h k).edist (f k p) (f k x) ≤ (h k).pathELength (f k ∘ γ) 0 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : N k → Type _) :=
      ⟨(h k).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hη (by simp [hγ0])
      (by simp [hγ1]) zero_le_one
  have hlen := xrL g (h k) hγ hfγ
    (fun t ht => hk (γ t) (mem_image_of_mem γ ht))
  change _ < ENNReal.ofReal (2 * A)
  calc
    _ ≤ 2 * g.pathELength γ 0 1 := hdist.trans hlen
    _ < 2 * ENNReal.ofReal A :=
      (ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)) uj
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
end PoincareMT.je
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.je
theorem xrX
    {X F : Type*} [Qk F]
    {U : Set X} {a C : ℝ} (f : ℕ → ℝ × X → F)
    (B0 : X → F) (aG6 : ℝ × X → F)
    (hzero : ∀ x ∈ U, Tendsto (fun k => f k (0, x)) atTop (𝓝 (B0 x)))
    (aec : ∀ t ∈ Ioo a 0, ∀ x ∈ U,
      Tendsto (fun k => f k (t, x)) atTop (𝓝 (aG6 (t, x))))
    (hbound : ∀ t ∈ Ioo a 0, ∀ x ∈ U,
      ∀ᶠ k in atTop, ‖f k (t, x) - f k (0, x)‖ ≤ C * |t|) :
    ∀ t ∈ Ioo a 0, ∀ x ∈ U, ‖aG6 (t, x) - B0 x‖ ≤ C * |t| := by
  intro t ht x hx
  exact le_of_tendsto (((aec t ht x hx).sub (hzero x hx)).norm) (hbound t ht x hx)
theorem xrY
    {X F : Type*} [Qc X] [Qk F]
    {U : Set X} {a C : ℝ} (B0 : X → F) (aG6 : ℝ × X → F) (x0 : X)
    (hB0 : Qo B0 U x0)
    (hbound : ∀ t ∈ Ioo a 0, ∀ x ∈ U, ‖aG6 (t, x) - B0 x‖ ≤ C * |t|) :
    Qo
      (fun p : ℝ × X => if p.1 < 0 then aG6 p else B0 p.2)
      (Ioc a 0 ×ˢ U) (0, x0) := by
  let G : ℝ × X → F := fun p => if p.1 < 0 then aG6 p else B0 p.2
  let l := 𝓝[Ioc a 0 ×ˢ U] (0, x0)
  have fO : Tendsto (fun p : ℝ × X => p.1) l (𝓝 0) :=
    (continuous_fst.tendsto (0, x0)).mono_left inf_le_left
  have kJ : Tendsto (fun p : ℝ × X => p.2) l (𝓝[U] x0) := by
    dsimp [l]
    rw [nhdsWithin_prod_eq]
    exact tendsto_snd
  have yP : Tendsto (fun p : ℝ × X => B0 p.2) l (𝓝 (B0 x0)) :=
    Tendsto.comp hB0 kJ
  have j4 : Tendsto (fun p : ℝ × X => C * |p.1| + ‖B0 p.2 - B0 x0‖)
      l (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ × X => C) l (𝓝 C)).mul
      fO.abs).add ((yP.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ × X => B0 x0) l (𝓝 (B0 x0)))).norm)
  have hG0 : G (0, x0) = B0 x0 := by simp [G]
  change Tendsto G l (𝓝 (G (0, x0)))
  rw [hG0, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ j4
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpoint : ‖G p - B0 p.2‖ ≤ C * |p.1| := by
    by_cases ht : p.1 < 0
    · simpa only [G, if_pos ht] using hbound p.1 ⟨hp.1.1, ht⟩ p.2 hp.2
    · have ht0 : p.1 = 0 := le_antisymm hp.1.2 (le_of_not_gt ht)
      simp only [G, if_neg ht, sub_self, norm_zero, ht0, abs_zero, mul_zero, le_refl]
  exact (norm_sub_le_norm_sub_add_norm_sub (G p) (B0 p.2) (B0 x0)).trans
    (add_le_add hpoint le_rfl)
end PoincareMT.je
end
section
noncomputable section
open Bundle Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F M N : Type*}
  [Qk E] [Ql ℝ E] [FiniteDimensional ℝ E]
  [Qs E] [Qz E]
  [Qk F] [Ql ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace M] [Qe E M] [Qf 𝓘(ℝ, E) ∞ M]
  [LocallyCompactSpace M]
  [RiemannianBundle (Qb 𝓘(ℝ, E) : M → Type _)]
  [Qx E (Qb 𝓘(ℝ, E) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
  [MetricSpace N] [Qe F N] [Qf 𝓘(ℝ, F) ∞ N]
  [RiemannianBundle (Qb 𝓘(ℝ, F) : N → Type _)]
  [Qx F (Qb 𝓘(ℝ, F) : N → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) N]
theorem yvm
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : Qg M E) (h : Qg N F)
    (hes : Qd 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hei : Qd 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hhs : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h h.source)
    (hhi : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h.symm h.target)
    (ρ : M → ℝ) (hρ : Qn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ)
    (cKt : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (jZr : Qm (tsupport ρ)) (hsupp : tsupport ρ ⊆ e.source)
    (f : C(M, N)) (hfsupp : MapsTo f (tsupport ρ) h.source)
    (L : ℝ≥0) (hf : LipschitzWith L f)
    (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ g : C(M, N),
      (∀ x, ρ =ᶠ[𝓝 x] 1 → Qh 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
      (∀ x, Qh 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x →
        Qh 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
      ContinuousMap.Homotopic g f ∧ (∀ x, dist (g x) (f x) < ε) ∧
      ∀ x, ∃ V ∈ 𝓝 x, LipschitzOnWith (L + ⟨σ, hσ.le⟩) g V := by
  classical
  let U₀ : Set M := e.source ∩ f ⁻¹' h.source
  have hU₀ : IsOpen U₀ := e.open_source.inter (h.open_source.preimage f.continuous)
  have p2B : tsupport ρ ⊆ U₀ := fun x hx => ⟨hsupp hx, hfsupp hx⟩
  let V₀ : Set E := e.target ∩ e.symm ⁻¹' U₀
  have hV₀ : IsOpen V₀ := e.isOpen_inter_preimage_symm hU₀
  have jU : Qj (fun z => h (f (e.symm z))) V₀ := by
    intro z hz
    exact ((h.continuousAt hz.2.2).comp (f := fun z => f (e.symm z))
      (f.continuous.continuousAt.comp (f := e.symm)
        (e.continuousAt_symm hz.1))).continuousWithinAt
  have himage : Qm (e '' tsupport ρ) :=
    jZr.image_of_continuousOn (e.continuousOn.mono hsupp)
  have yvL : e '' tsupport ρ ⊆ V₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e.map_source (hsupp hx), ?_⟩
    simpa only [mem_preimage, e.left_inv (hsupp hx)] using p2B hx
  obtain ⟨cu6, lWF, hcompact, r, hr, hext⟩ :=
    yvy himage hV₀ yvL jU
  let U : Set M := U₀ ∩ e ⁻¹' thickening r (e '' tsupport ρ)
  have hU : IsOpen U :=
    (e.continuousOn.mono (fun _ hy => hy.1)).isOpen_inter_preimage hU₀
      isOpen_thickening
  have hUe : U ⊆ e.source := fun _ hy => hy.1.1
  have hfU : MapsTo f U h.source := fun _ hy => hy.1.2
  have hSU : tsupport ρ ⊆ U := fun x hx =>
    ⟨p2B hx, self_subset_thickening hr _ ⟨x, hx, rfl⟩⟩
  have jZs (x : M) (hx : x ∈ U) : cu6 (e x) = h (f x) := by
    rw [hext (thickening_subset_cthickening _ _ hx.2)]
    change h (f (e.symm (e x))) = h (f x)
    rw [e.left_inv (hUe hx)]
  have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hes.mdifferentiableOn (by norm_num), hei.mdifferentiableOn (by norm_num)⟩
  have hh : h.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) :=
    ⟨hhs.mdifferentiableOn (by norm_num), hhi.mdifferentiableOn (by norm_num)⟩
  have ih7 : ∀ᶠ c : ℝ in 𝓝 1,
      c * (c * (L : ℝ) * (c * c)) < (L : ℝ) + σ := by
    have hc : Jc (fun c : ℝ => c * (c * (L : ℝ) * (c * c))) 1 := by
      fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using hσ)
  have hCpos : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, yvM⟩ := (hCpos.and (nhdsWithin_le_nhds ih7)).exists
  let C : ℝ≥0 := ⟨c, (zero_lt_one.trans hc).le⟩
  have hC : 1 < C := hc
  let L₀ : ℝ≥0 := C * L * (C * C)
  have yvN : (C : ℝ) * (L₀ : ℝ) < (L : ℝ) + σ := yvM
  obtain ⟨s, B, K, W, D, R, hR, hK, hKU, hcover, hW, hD,
      b87, p2C, hInv, mbH, b5g⟩ :=
    yvO e h he hh hes hei hhs hhi hf hρ
      hU hUe hfU jZr hSU jZs hC
  letI (i : s) : FiniteDimensional ℝ (Qb 𝓘(ℝ, F) (f i.1.1)) :=
    FiniteDimensional.of_injective (B i).symm.toLinearMap (B i).symm.injective
  letI (i : s) : CompleteSpace (Qb 𝓘(ℝ, F) (f i.1.1)) :=
    FiniteDimensional.complete ℝ _
  have yvP : ∀ᶠ d : ℝ in 𝓝 0,
      (C : ℝ) * d < ε ∧
        ∀ i : s, (C : ℝ) * ((L₀ : ℝ) + (D i : ℝ) * d) < (L : ℝ) + σ := by
    apply Filter.Eventually.and
    · exact (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using hε)
    · apply eventually_all.mpr
      intro i
      exact (continuousAt_const.mul
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_lt
          continuousAt_const (by simpa using yvN)
  have hδpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, yvQ, lY4⟩ :=
    (hδpos.and (nhdsWithin_le_nhds yvP)).exists
  let δ : ℝ≥0 := ⟨d, hd.le⟩
  obtain ⟨φ, hφ, hG, _, lZ, hrange, zO⟩ :=
    yvB (μ := μ) K hK e
      (fun i => e.continuousOn.mono ((hKU i).trans hUe))
      (hcompact.uniformContinuous_of_continuous lWF) h B W hW p2C
      cKt (L := fun _ => L₀) (A := D) (δ := fun _ => δ) (C := fun _ => C)
      (fun _ => hd) mbH hInv hR hε b5g
  let G := bzT μ φ cu6
  have jZt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M) (hx : x ∈ U) :
      h (f x) + t • bB1 e h ρ f G x ∈ h.target := by
    by_cases hxS : x ∈ tsupport ρ
    · obtain ⟨i, hxi⟩ := hcover x hxS
      have hb := b87 i (hrange t ht i (interior_subset hxi))
      have heq : h (f x) + t • bB1 e h ρ f G x =
          aVn (fun y => t * ρ y) (fun y => cu6 (e y))
            (fun y => G (e y)) x := by
        dsimp [bB1, aVn]
        rw [jZs x hx]
        module
      rw [heq]
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb
    · simp only [bB1,
        image_eq_zero_of_notMem_tsupport hxS, zero_smul, smul_zero, add_zero]
      exact h.map_source (hfU hx)
  have iot (x : M) (hx : x ∈ U) :
      h (f x) + bB1 e h ρ f G x ∈ h.target := by
    simpa only [one_smul] using jZt 1 ⟨zero_le_one, le_rfl⟩ x hx
  let g : C(M, N) := ⟨cre e h U ρ f G,
    gnb e h hU hUe hρ.continuous f.continuous
      hG.continuous hSU hfU iot⟩
  have mbI (x : M) (hx : x ∉ tsupport ρ) : g x = f x :=
    (enQ e h U ρ f G hfU hx).self_of_nhds
  have mbJ (i : s) (x : M) (hx : x ∈ K i) :
      g x = h.symm (aVn ρ (fun y => cu6 (e y)) (fun y => G (e y)) x) := by
    rw [show g x = cre e h U ρ f G x from rfl,
      gmV e h U ρ f G (hKU i hx)]
    simp only [aVn, Function.comp_apply, jZs x (hKU i hx)]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact gmS
      e h hU hUe hG hes hhi hSU iot hx
  · intro x hx
    exact gmT
      e h hU hUe hρ hG hes hhs hhi hSU hfU iot hx
  · exact (show ContinuousMap.Homotopic f g from
      ⟨gmU e h hU hUe ρ f G hρ.continuous
        hG.continuous hSU hfU (fun t x hx => jZt t t.property x hx)⟩).symm
  · intro x
    by_cases hxS : x ∈ tsupport ρ
    · obtain ⟨i, hxi⟩ := hcover x hxS
      have hxK := interior_subset hxi
      have hb := hrange 1 ⟨zero_le_one, le_rfl⟩ i hxK
      simp only [one_mul] at hb
      have bVT : dist
          (B i (aVn ρ (fun y => cu6 (e y)) (fun y => G (e y)) x))
          (B i (cu6 (e x))) ≤ (δ : ℝ) := by
        simpa only [aVn, map_add, map_smul] using
          (faA (ρ := ρ)
            (f := fun y => B i (cu6 (e y))) (g := fun y => B i (G (e y)))
            (x := x) (cKt x) (lZ i x hxK).le)
      calc
        dist (g x) (f x) = dist
            (h.symm ((B i).symm
              (B i (aVn ρ (fun y => cu6 (e y)) (fun y => G (e y)) x))))
            (h.symm ((B i).symm (B i (cu6 (e x))))) := by
          rw [(B i).symm_apply_apply, (B i).symm_apply_apply,
            jZs x (hKU i hxK), h.left_inv (hfU (hKU i hxK)), mbJ i x hxK]
        _ ≤ (C : ℝ) * dist
            (B i (aVn ρ (fun y => cu6 (e y)) (fun y => G (e y)) x))
            (B i (cu6 (e x))) := (hInv i).dist_le_mul _ hb _ (p2C i hxK)
        _ ≤ (C : ℝ) * δ := mul_le_mul_of_nonneg_left bVT C.coe_nonneg
        _ < ε := yvQ
    · rw [mbI x hxS, dist_self]
      exact hε
  · intro x
    by_cases hxS : x ∈ tsupport ρ
    · obtain ⟨i, hxi⟩ := hcover x hxS
      refine ⟨K i, mem_of_superset (isOpen_interior.mem_nhds hxi) interior_subset, ?_⟩
      have hconstant : C * (L₀ + D i * δ) ≤ L + ⟨σ, hσ.le⟩ := by
        exact_mod_cast (lY4 i).le
      intro y hy z hz
      rw [mbJ i y hy, mbJ i z hz]
      exact ((zO i).weaken hconstant) hy hz
    · refine ⟨(tsupport ρ)ᶜ, (isClosed_tsupport ρ).isOpen_compl.mem_nhds hxS, ?_⟩
      intro y hy z hz
      rw [mbI y hy, mbI z hz]
      exact (hf.weaken (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ ⟨σ, hσ.le⟩ from
        zero_le))) y z
end PoincareMT.au6.Transport
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {X Y : Type v} [Qc X] [Qc Y]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qe (Qa ℝ (Fin 3)) Y]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y]
theorem lnS (e : Qg X Y)
    (hs : Qd (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (hg : ∀ x ∈ e.source, ∀ a b : Qb (𝓡 3) x,
      g.inner x a b = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x a) (mfderiv (𝓡 3) (𝓡 3) e x b))
    (y : Y) (hy : y ∈ e.target) (a b : Qb (𝓡 3) y) :
    h.inner y a b = g.inner (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y a) (mfderiv (𝓡 3) (𝓡 3) e.symm y b) := by
  have iJ : (fun z => e (e.symm z)) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hf := ((hs _ (e.map_target hy)).contMDiffAt
    (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp)
  have hinv := ((hi _ hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp y hf hinv
  have hd (v : Qb (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = v := by
    have he := hc.symm.trans (iJ.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3))
    calc
      _ = mfderiv (𝓡 3) (𝓡 3) id y v := congrArg (fun L => L v) he
      _ = v := by rw [mfderiv_id]; rfl
  have hm := hg _ (e.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y a) (mfderiv (𝓡 3) (𝓡 3) e.symm y b)
  have hm' : h.inner (e (e.symm y)) a b = g.inner (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y a) (mfderiv (𝓡 3) (𝓡 3) e.symm y b) := by
    simpa only [hd a, hd b] using hm.symm
  exact (congrArg (fun z => h.inner z a b) (e.right_inv hy)).symm.trans hm'
variable {ι : Type u} {Z : ι → Type v}
  [∀ i, Qc (Z i)]
  [∀ i, Qe (Qa ℝ (Fin 3)) (Z i)]
  [∀ i, Qf (𝓡 3) ∞ (Z i)]
  (e : ∀ i, Qg X (Z i))
  (hd : Pairwise (fun i j => Disjoint (e i).source (e j).source))
  (hs : ∀ i, Qd (𝓡 3) (𝓡 3) ∞ (e i) (e i).source)
  (hi : ∀ i, Qd (𝓡 3) (𝓡 3) ∞ (e i).symm (e i).target)
  (g : RiemannianMetric 3 X) (h : ∀ i, RiemannianMetric 3 (Z i))
  (hg : ∀ i x, x ∈ (e i).source → ∀ a b : Qb (𝓡 3) x,
    g.inner x a b = (h i).inner (e i x)
      (mfderiv (𝓡 3) (𝓡 3) (e i) x a) (mfderiv (𝓡 3) (𝓡 3) (e i) x b))
def l8w : ∀ i : Option ι, RiemannianMetric 3 (Piece X Z i)
  | none => g
  | some i => h i
include hs hi hg in
theorem yfh (i j : Option ι) (x : Piece X Z i)
    (hx : x ∈ ((overlaps e hd).transition i j).source)
    (a b : Qb (𝓡 3) x) :
    (l8w g h i).inner x a b =
      (l8w g h j).inner ((overlaps e hd).transition i j x)
        (mfderiv (𝓡 3) (𝓡 3) ((overlaps e hd).transition i j) x a)
        (mfderiv (𝓡 3) (𝓡 3) ((overlaps e hd).transition i j) x b) := by
  cases i with
  | none =>
    cases j with
    | none =>
      change g.inner x a b = g.inner x
        (mfderiv (𝓡 3) (𝓡 3) id x a) (mfderiv (𝓡 3) (𝓡 3) id x b)
      rw [mfderiv_id]
      rfl
    | some j => exact hg j x hx a b
  | some i =>
    cases j with
    | none => exact lnS (e i) (hs i) (hi i) g (h i) (hg i) x hx a b
    | some j =>
      by_cases hij : i = j
      · subst j
        rw [(overlaps e hd).self (some i)]
        change (h i).inner x a b = (h i).inner x
          (mfderiv (𝓡 3) (𝓡 3) id x a) (mfderiv (𝓡 3) (𝓡 3) id x b)
        rw [mfderiv_id]
        rfl
      · change x ∈ (cTL e i j).source at hx
        rw [foF e hd hij] at hx
        exact hx.elim
end PoincareMT.alE.Terminal.Gluing
end
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
structure l6E {A : a4w}
    {g₀ : k5} {F : anL g₀}
    {t gamma C : ℝ} {x : cZ}
    (N : bm4 A F t gamma C x) where
  cap : nJ (F.metric t)
  aaX : cap.epsilon = gamma
  pHe : cap.aan = C + 1
  a9U : cap.connection = F.connection t
  aCZ : cap.carrier = N.carrier
  dD9 : cap.vQ = N.vQ
  dFC : cap.aqJ = .euclidean
  contains : x ∈ cap.core
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def bhI
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M) (B : ℝ) : Prop :=
  0 < D.aF x ∧
    aje g D x ≤ B * D.aF x ^ (3 / 2 : ℝ) ∧
    |D.laplacian D.aF x + 2 * D.z6 x| ≤
      B * D.aF x ^ 2
structure iz2 where
  dER : ℝ
  x9k : 0 < dER
  dUE : ℝ
  x9l : 0 < dUE
  b9 :
    ∀ {M : Type u} [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M],
      ∀ (g : RiemannianMetric 3 M) (D : aO g) (N : d9 g),
        N.epsilon ≤ 1 / 200 →
        bhI g D N.center dER
  round :
    ∀ {M : Type u} [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M],
      ∀ (g : RiemannianMetric 3 M) (D : aO g) (epsilon : ℝ)
        (N : amn g epsilon),
        epsilon ≤ 1 / 200 → ∀ x ∈ N.carrier,
          bhI g D x dUE
  x9m :
    ∀ (atlas : a4w) {g₀ : k5}
      (F : anL g₀) (t epsilon : ℝ) (x : cZ)
      (I : Set ℝ),
      a6W atlas F t epsilon x I →
      epsilon ≤ 1 / 200 → 0 ∈ I →
      bhI (F.metric t) (F.connection t) x dER
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable (F : uO.{u})
noncomputable def bMO (b : dFQ F) (t : ℝ)
    (ht : t ∈ (F.box b.1).interval) :
    Qg (Qa ℝ (Fin 3)) (F.slice t).carrier :=
  (chartAt (Qa ℝ (Fin 3)) b.2).symm.trans (ytC F b.1 t ht)
theorem p1F (b : dFQ F) (t : ℝ)
    (ht : t ∈ (F.box b.1).interval) :
    Qd (𝓡 3) (𝓡 3) ∞ (bMO F b t ht)
      (bMO F b t ht).source :=
  ((F.box b.1).aa6 t ht).contMDiffOn.comp' contMDiffOn_chart_symm
theorem ytD (b : dFQ F) (t : ℝ)
    (ht : t ∈ (F.box b.1).interval) :
    Qd (𝓡 3) (𝓡 3) ∞ (bMO F b t ht).symm
      (bMO F b t ht).target :=
  contMDiffOn_chart.comp' ((F.box b.1).yF t ht)
noncomputable def c3q (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval) :
    Qg (Qa ℝ (Fin 3)) (Qa ℝ (Fin 3)) :=
  (bMO F b t hb).trans (bMO F c t hc).symm
theorem ma3 (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval) :
    Qu ℝ ∞ (c3q F b c t hb hc)
      (c3q F b c t hb hc).source :=
  ((ytD F c t hc).comp'
    (p1F F b t hb)).contDiffOn
theorem ytr (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval) :
    Qu ℝ ∞ (c3q F b c t hb hc).symm
      (c3q F b c t hb hc).target :=
  ma3 F c b t hc hb
theorem ma4 (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval)
    (s : ℝ) (hsb : s ∈ (F.box b.1).interval) (hsc : s ∈ (F.box c.1).interval)
    (x : Qa ℝ (Fin 3))
    (hx : x ∈ (c3q F b c t hb hc).source) :
    bMO F b s hsb x =
      bMO F c s hsc (c3q F b c t hb hc x) := by
  have h := (bMO F c t hc).right_inv hx.2
  exact F.aAZ b.1 c.1 t hb hc _ _ h.symm s hsb hsc
theorem p1G (b : dFQ F) (t : ℝ)
    (ht : t ∈ (F.box b.1).interval) (x : Qa ℝ (Fin 3))
    (hx : x ∈ (bMO F b t ht).source)
    (v w : Qa ℝ (Fin 3)) :
    (F.metric t).inner (bMO F b t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (bMO F b t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (bMO F b t ht) x w) =
        (gKB F b).metric (t, x) v w := by
  let chart := chartAt (Qa ℝ (Fin 3)) b.2
  have lC := (iBQ b.2 x hx.1).mdifferentiableAt
    (by simp)
  have hf := ((F.box b.1).aa6 t ht (chart.symm x)).mdifferentiableAt
    (by simp)
  change (F.metric t).inner ((F.box b.1).forward t ht (chart.symm x))
    (mfderiv (𝓡 3) (𝓡 3) ((F.box b.1).forward t ht ∘ chart.symm) x v)
    (mfderiv (𝓡 3) (𝓡 3) ((F.box b.1).forward t ht ∘ chart.symm) x w) = _
  rw [mfderiv_comp_apply x hf lC v, mfderiv_comp_apply x hf lC w]
  exact (F.box b.1).amg t ht (chart.symm x) _ _
theorem p1H (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval)
    (s : ℝ) (hsb : s ∈ (F.box b.1).interval) (hsc : s ∈ (F.box c.1).interval)
    (x : Qa ℝ (Fin 3))
    (hx : x ∈ (c3q F b c t hb hc).source)
    (v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (bMO F c s hsc)
      (c3q F b c t hb hc x)
      (fderiv ℝ (c3q F b c t hb hc) x v) =
        mfderiv (𝓡 3) (𝓡 3) (bMO F b s hsb) x v := by
  let e := c3q F b c t hb hc
  have hcx : e x ∈ (bMO F c s hsc).source :=
    ⟨(e.map_source hx).1.1, mem_univ _⟩
  have hC := ((p1F F c s hsc).contMDiffAt
    ((bMO F c s hsc).open_source.mem_nhds hcx)).mdifferentiableAt (by simp)
  have he := ((ma3 F b c t hb hc).contDiffAt
    (e.open_source.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp)
  have heq : bMO F c s hsc ∘ e =ᶠ[𝓝 x] bMO F b s hsb := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (ma4 F b c t hb hc s hsb hsc y hy).symm
  have h := mfderiv_comp_apply x hC he v
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at h
  exact h.symm
theorem yts (b c : dFQ F) (t : ℝ)
    (hb : t ∈ (F.box b.1).interval) (hc : t ∈ (F.box c.1).interval)
    (s : ℝ) (hsb : s ∈ (F.box b.1).interval) (hsc : s ∈ (F.box c.1).interval)
    (x : Qa ℝ (Fin 3))
    (hx : x ∈ (c3q F b c t hb hc).source)
    (v w : Qa ℝ (Fin 3)) :
    (gKB F b).metric (s, x) v w =
      (gKB F c).metric (s, c3q F b c t hb hc x)
        (fderiv ℝ (c3q F b c t hb hc) x v)
        (fderiv ℝ (c3q F b c t hb hc) x w) := by
  let e := c3q F b c t hb hc
  have hbx : x ∈ (bMO F b s hsb).source := ⟨hx.1.1, mem_univ _⟩
  have hcx : e x ∈ (bMO F c s hsc).source :=
    ⟨(e.map_source hx).1.1, mem_univ _⟩
  rw [← p1G F b s hsb x hbx,
    ← p1G F c s hsc (e x) hcx,
    p1H F b c t hb hc s hsb hsc x hx v,
    p1H F b c t hb hc s hsb hsc x hx w,
    ma4 F b c t hb hc s hsb hsc x hx]
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X] {A : apE n X}
  (R : bDt A)
  {E : Type*} [Qk E] [Ql ℝ E]
  {H : Type*} [Qc H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qe H M]
  {V : Type*} [Qk V] [Ql ℝ V]
  {H' : Type*} [Qc H'] {IN : ModelWithCorners ℝ V H'}
  {N : Type*} [Qc N] [Qe H' N]
theorem ytH (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain})
    (t : (R.oZ.interval L).Point) (f : (R.oZ.interval K).Point → N)
    (hf : Qh (𝓡∂ 1) IN ∞
      (f ∘ aGP (R.oZ.interval L)
        (R.oZ.interval K) h) t) :
    Qh (𝓡∂ 1) IN ∞ f
      (aGP (R.oZ.interval L)
        (R.oZ.interval K) h t) := by
  let j := aGP (R.oZ.interval L) (R.oZ.interval K) h
  have hj := R.foR K L h ho t
  have hi : hj.localInverse (j t) = t := hj.localInverse_left_inv hj.localInverse_mem_target
  have hf' : Qh (𝓡∂ 1) IN ∞ (f ∘ j) (hj.localInverse (j t)) := by
    rw [hi]
    exact hf
  apply (hf'.comp (j t) hj.localInverse_contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hj.localInverse_eventuallyEq_right] with s hs
  exact congrArg f hs.symm
theorem ytF (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain})
    (p : (R.oZ.interval L).Point × M)
    (f : (R.oZ.interval K).Point × M → N)
    (hf : Qh ((𝓡∂ 1).prod IM) IN ∞
      (f ∘ Prod.map (aGP (R.oZ.interval L)
        (R.oZ.interval K) h) id) p) :
    Qh ((𝓡∂ 1).prod IM) IN ∞ f
      (aGP (R.oZ.interval L)
        (R.oZ.interval K) h p.1, p.2) := by
  let j := aGP (R.oZ.interval L) (R.oZ.interval K) h
  have hj := R.foR K L h ho p.1
  have hi : hj.localInverse (j p.1) = p.1 :=
    hj.localInverse_left_inv hj.localInverse_mem_target
  have hf' : Qh ((𝓡∂ 1).prod IM) IN ∞ (f ∘ Prod.map j id)
      (hj.localInverse (j p.1), p.2) := by
    rw [hi]
    exact hf
  have hinv : Qh ((𝓡∂ 1).prod IM) ((𝓡∂ 1).prod IM) ∞
      (fun q : (R.oZ.interval K).Point × M => (hj.localInverse q.1, q.2))
      (j p.1, p.2) :=
    (hj.localInverse_contMDiffAt.comp (j p.1, p.2) contMDiffAt_fst).prodMk contMDiffAt_snd
  apply (hf'.comp (j p.1, p.2) hinv).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt hj.localInverse_eventuallyEq_right] with q hq
  exact congrArg (fun s => f (s, q.2)) hq.symm
theorem p1E (I : mO) (t : I.domain)
    {U : Set I.domain} (hU : U ∈ 𝓝 t) :
    ∃ J : mO, ∃ h : J.domain ⊆ I.domain,
      t.val ∈ J.domain ∧ IsOpen {s : I.domain | s.val ∈ J.domain} ∧
        ∀ s : J.domain, (⟨s.val, h s.property⟩ : I.domain) ∈ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let S : Set ℝ := I.domain ∩ Metric.ball t.val r
  have htS : t.val ∈ S := ⟨t.property, Metric.mem_ball_self hr⟩
  have hacc : AccPt t.val (𝓟 S) :=
    ((exE I t.val t.property).inter (Metric.ball_mem_nhds _ hr)).accPt
  obtain ⟨s, hs, hst⟩ := accPt_iff_nhds.mp hacc univ univ_mem
  let J : mO := {
    domain := S
    ordConnected := ((gKH I).inter (convex_ball _ _)).ordConnected
    nontrivial := ⟨s, hs.2, t.val, htS, hst⟩
  }
  refine ⟨J, inter_subset_left, htS, ?_, fun s => hrU s.property.2⟩
  have he : {s : I.domain | s.val ∈ J.domain} = Metric.ball t r := by
    ext s
    change (s.val ∈ I.domain ∧ dist s.val t.val < r) ↔ dist s t < r
    simp only [s.property, true_and, Subtype.dist_eq]
  rw [he]
  exact Metric.isOpen_ball
end Poincare.l9.Realization
end
section
open Set
namespace PoincareMT.Proofs.wI
theorem l96 {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hab : t 0 < t (Fin.last m)) {s : ℝ} (hs : s ∈ Icc (t 0) (t (Fin.last m))) :
    ∃ i : Fin m, t i.castSucc < t i.succ ∧ s ∈ Icc (t i.castSucc) (t i.succ) := by
  induction m with
  | zero => simp at hab
  | succ m ih =>
    let c := t (Fin.last m).castSucc
    have hac : t 0 ≤ c := ht (Fin.zero_le _)
    by_cases hsc : s ≤ c
    · by_cases cAX : t 0 < c
      · obtain ⟨i, hi, hsi⟩ := ih (fun j => t j.castSucc)
          (fun _ _ hj => ht hj) cAX ⟨hs.1, hsc⟩
        exact ⟨i.castSucc, hi, hsi⟩
      · have hca : c = t 0 := le_antisymm (le_of_not_gt cAX) hac
        have hcs : c ≤ s := hca ▸ hs.1
        exact ⟨Fin.last m, hca.le.trans_lt hab, hcs, hs.2⟩
    · exact ⟨Fin.last m, (lt_of_not_ge hsc).trans_le hs.2,
        (lt_of_not_ge hsc).le, hs.2⟩
theorem ynA {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : Monotone t) {i j : Fin m} (hij : i < j)
    (hi : t i.castSucc < t i.succ) (hj : t j.castSucc < t j.succ)
    {s : ℝ} (hsi : s ∈ Icc (t i.castSucc) (t i.succ))
    (hsj : s ∈ Icc (t j.castSucc) (t j.succ)) :
    s = t i.succ ∧ s = t j.castSucc ∧ s ∈ Ioo (t 0) (t (Fin.last m)) := by
  have horder : t i.succ ≤ t j.castSucc := ht (by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij)
  have hright : s = t i.succ := le_antisymm hsi.2 (horder.trans hsj.1)
  have hleft : s = t j.castSucc := le_antisymm (hsi.2.trans horder) hsj.1
  refine ⟨hright, hleft, ?_, ?_⟩
  · rw [hright]
    exact (ht (Fin.zero_le _)).trans_lt hi
  · rw [hleft]
    exact hj.trans_le (ht (Fin.le_last _))
theorem ynF {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (k : Fin (m + 1)) (i : Fin m) (hk : t k ∈ Icc (t i.castSucc) (t i.succ)) :
    t k = t i.castSucc ∨ t k = t i.succ := by
  by_cases hki : k ≤ i.castSucc
  · exact Or.inl (le_antisymm (ht hki) hk.1)
  · have hik : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      have hh : ¬ k.val ≤ i.val := hki
      exact Nat.succ_le_of_lt (lt_of_not_ge hh)
    exact Or.inr (le_antisymm hk.2 (ht hik))
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
def ah5.jTM {epsilon : ℝ} {x : cZ}
    (P : ah5 epsilon⁻¹ x) : axX epsilon ≃ₜ P.carrier where
  toFun z := ⟨P.coordinate (z.1, z.2.1), by
    rw [← P.baW]
    exact ⟨(z.1, z.2.1), ⟨Set.mem_univ _, z.2.2⟩, rfl⟩⟩
  invFun y := ((P.inverse y.1).1, ⟨(P.inverse y.1).2, P.inverse_domain y.1 y.2⟩)
  left_inv z := by
    have h := P.aZ1
      (show (z.1, z.2.1) ∈ Set.univ ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ from
        ⟨Set.mem_univ z.1, z.2.2⟩)
    apply Prod.ext
    · change (P.inverse (P.coordinate (z.1, z.2.1))).1 = z.1
      exact congrArg (fun q : e8 => q.1) h
    · apply Subtype.ext
      change (P.inverse (P.coordinate (z.1, z.2.1))).2 = z.2.1
      exact congrArg (fun q : e8 => q.2) h
  right_inv y := Subtype.ext (P.aZ2 y.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact P.av5.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨Set.mem_univ z.1, z.2.2⟩)
  continuous_invFun := by
    have h := P.yF.continuousOn.comp_continuous continuous_subtype_val
      (fun y : P.carrier => y.2)
    exact h.fst.prodMk (h.snd.subtype_mk _)
noncomputable def ev2.tod9
    {atlas : a4w} {g : RiemannianMetric 3 cZ}
    {D : aO g} {epsilon : ℝ} (N : ev2 atlas g D epsilon) :
    d9 g where
  epsilon := epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := D.aF N.center ^ (-1 / 2 : ℝ)
  iO := Real.rpow_pos_of_pos N.ahx _
  center := N.center
  connection := D
  aiy := N.ahx
  aye := rfl
  carrier := N.patch.carrier
  rO := N.patch.rO
  coordinate := N.patch.jTM
  cO := N.patch.coordinate
  cO_eq := fun _ => rfl
  acz := N.patch.av5
  dD := N.patch.inverse
  aa3 := fun y hy => ⟨Set.mem_univ _, N.patch.inverse_domain y hy⟩
  dD_left := fun z =>
    N.patch.aZ1 ⟨Set.mem_univ z.1, z.2.2⟩
  dD_right := fun y hy => Subtype.ext (N.patch.aZ2 hy)
  afX := N.patch.yF
  lK := N.patch.fUu
  amF := rfl
  aay := by
    obtain ⟨z, hz⟩ := N.patch.brd
    exact ⟨(z, 0), ⟨Set.mem_univ _, rfl⟩, hz⟩
  abQ := by
    rintro y ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    rw [hs0, ← N.patch.baW]
    exact ⟨(z, 0), ⟨Set.mem_univ _, by
      constructor <;> linarith [N.patch.length_pos]⟩, rfl⟩
  aj0 := ⟨by
    have jg : (D.aF N.center ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
        D.aF N.center := by
      rw [inv_pow, ← Real.rpow_mul_natCast N.ahx.le (-1 / 2) 2]
      norm_num [Real.rpow_neg_one]
    simpa only [fUv, jg] using N.close⟩
def a6W.gHS
    {atlas : a4w} {g₀ : k5}
    {F : anL g₀} {t epsilon : ℝ} {x : cZ}
    {I : Set ℝ} (N : a6W atlas F t epsilon x I) (hzero : 0 ∈ I) :
    ev2 atlas (F.metric t) (F.connection t) epsilon where
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  center := x
  ahx := N.ahx
  patch := N.patch
  close := by
    obtain ⟨hsmooth, bound, hbound, lZ⟩ := N.close
    refine ⟨?_, bound, hbound, ?_⟩
    · simpa only [zero_div, add_zero] using hsmooth 0 hzero
    · simpa only [zero_div, add_zero] using lZ 0 hzero
end PoincareMT
end
section
open scoped Manifold ContDiff
namespace PoincareMT.adY
theorem pDu (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    aav A = Matrix.toEuclideanLin A.1 := rfl
theorem cJG (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (aav A) x =
      (Matrix.toEuclideanLin A.1).toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv, pDu]
  exact (Matrix.toEuclideanLin A.1).toContinuousLinearMap.hasFDerivAt.fderiv
theorem xi9 (g₀ : k5)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x v w : cZ) :
    g₀.metric.inner (Matrix.toEuclideanLin A.1 x)
      (Matrix.toEuclideanLin A.1 v) (Matrix.toEuclideanLin A.1 w) =
        g₀.metric.inner x v w := by
  have h := g₀.apb A x v w
  simp only [cJG] at h
  exact h
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {C D : l5.{u}}
  {origin scale : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set D.carrier}
theorem iyL
    (e : abI F C origin scale I U)
    (e' : abI F D origin scale I V)
    (hI : I.OrdConnected) {x : C.carrier} (hx : x ∈ U) {y : D.carrier} (hy : y ∈ V)
    {s : ℝ} (hs : s ∈ I) (heq : e.aaF s hs x = e'.aaF s hs y) :
    ∀ t (ht : t ∈ I), e.aaF t ht x = e'.aaF t ht y := by
  let f : I → F.point := fun t => e.aaF t.1 t.2 x
  let g : I → F.point := fun t => e'.aaF t.1 t.2 y
  have hf : Ja f := e.embedding.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨x, hx⟩ : U))))
  have hg : Ja g := e'.embedding.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨y, hy⟩ : V))))
  have hopen : IsOpen {t : I | f t = g t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨b, z, delta, hdelta, hb⟩ := e.aAZ t.1 t.2 x hx
    obtain ⟨b', z', aNH, dMR, hb'⟩ := e'.aAZ t.1 t.2 y hy
    obtain ⟨htb, xVj⟩ := hb t.1 t.2 (by simpa using hdelta)
    obtain ⟨htb', xVk⟩ := hb' t.1 t.2 (by simpa using dMR)
    have yI : e.forward t.1 t.2 x = e'.forward t.1 t.2 y :=
      eq_of_heq (Sigma.mk.inj_iff.mp ht).2
    have aap : (F.box b).forward _ htb z = (F.box b').forward _ htb' z' :=
      xVj.symm.trans (yI.trans xVk)
    have iJ : {v : I | |v.1 - t.1| < min delta aNH} ∈ 𝓝 t := by
      apply (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const).mem_nhds
      simpa using lt_min hdelta dMR
    apply mem_of_superset iJ
    intro v hv
    obtain ⟨hvb, bvh⟩ := hb v.1 v.2 ((lt_min_iff.mp hv).1)
    obtain ⟨xVl, xVm⟩ := hb' v.1 v.2 ((lt_min_iff.mp hv).2)
    have xVn := bvh.trans
      ((F.aAZ b b' _ htb htb' z z' aap _ hvb xVl).trans xVm.symm)
    exact congrArg (fun a => (⟨origin + v.1 / scale, a⟩ : F.point)) xVn
  have : PreconnectedSpace I := Subtype.preconnectedSpace hI.convex.isPreconnected
  have : T2Space F.point := F.dni
  have huniv : {t : I | f t = g t} = univ :=
    (show IsClopen {t : I | f t = g t} from ⟨isClosed_eq hf hg, hopen⟩).eq_univ
      ⟨⟨s, hs⟩, heq⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : I) ∈ {t : I | f t = g t} := by
    rw [huniv]
    exact mem_univ _
  exact hmem
theorem jVZ
    (e : abI F C origin scale I U)
    (e' : abI F D origin scale J V)
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    {x : C.carrier} (hx : x ∈ U) {y : D.carrier} (hy : y ∈ V)
    {s : ℝ} (hs : s ∈ I) (hs' : s ∈ J)
    (heq : e.aaF s hs x = e'.aaF s hs' y) :
    ∀ t (ht : t ∈ I) (ht' : t ∈ J), e.aaF t ht x = e'.aaF t ht' y := by
  have h := iyL (e.restrict inter_subset_left Subset.rfl)
    (e'.restrict inter_subset_right Subset.rfl) (hI.inter hJ) hx hy
    (s := s) ⟨hs, hs'⟩ heq
  intro t ht ht'
  exact h t ⟨ht, ht'⟩
end PoincareMT.M32
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
theorem xUC
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (h : |D.laplacian D.aF x| ≤ (D.aF x) ^ 2 / 6) :
    (D.aF x) ^ 2 / 2 ≤
      D.laplacian D.aF x + 2 * D.z6 x := by
  have htrace := D.ibx x
  norm_num only [Nat.cast_ofNat] at htrace
  have nW := (abs_le.mp h).1
  linarith
end PoincareMT.M32
end
section
namespace PoincareMT
theorem aiP.wSI
    {epsilon : ℝ} {I J : Set ℝ} {B : ℝ → abl}
    (h : aiP epsilon I B) (hJI : J ⊆ I) :
    aiP epsilon J B := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := h
  exact ⟨fun u hu => hsmooth u (hJI hu), bound, hbound,
    fun u hu => nQ u (hJI hu)⟩
theorem aiP.fVC
    {epsilon : ℝ} {I : Set ℝ} {B : ℝ → abl}
    (h : aiP epsilon I B) {u : ℝ} (hu : u ∈ I) :
    acF epsilon u (B u) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := h
  exact ⟨hsmooth u hu, bound, hbound, nQ u hu⟩
end PoincareMT
end
