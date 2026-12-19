/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part242
import PoincareCore.Part243
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem qAh
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C)
    {h : S2 → Real} (hh : Continuous h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    (F : Qa (S1 × Real) S2) {a l u : Real}
    (hla : l < a) (hFs : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    (jG : ∀ p ∈ C, a ≤ h p)
    (D : adw v g B) (hD : D ∈ L)
    (hc : D.center ∈ Ioo l u)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1)
    (hpF : p ∈ F.target)
    (dTR : ∃ q ∈ C, D.center < h q) : D.scale < 0 := by
  have fq : D.chart '' sphere (0 : E2) 1 ⊆ C := fun z hz =>
    ((dr8 L hpair lP D hD).superset hz).1
  have axY : ∀ z ∈ D.chart '' sphere (0 : E2) 1, h z = D.center :=
    fun z hz => ((acP z (fq hz)).eq_of_nhds).trans
      (D.cv4 z hz)
  by_contra hnot
  have hs : 0 < D.scale := lt_of_le_of_ne (le_of_not_gt hnot) D.aIq.symm
  have j4 := D.zWv hs hh F hFs
    ju hc axY hp hpF (acP p (fq hp))
  have ko : ∀ z ∈ C ∩ F.target, h z ∈ Icc a D.center := by
    intro z hz
    refine ⟨jG z hz.1, ?_⟩
    by_contra zWw
    have hzt := ju (F.symm z).1 (F.symm z).2 (hFs ▸ F.map_target hz.2).2
    rw [F.right_inv hz.2] at hzt
    have hzD := j4 (show z ∈ F '' (univ ×ˢ Ioo D.center u) from
      ⟨F.symm z, ⟨mem_univ _, hzt ▸ lt_of_not_ge zWw,
        (hFs ▸ F.map_target hz.2).2.2⟩, F.right_inv hz.2⟩)
    exact (lP ▸ hz.1) (mem_iUnion_of_mem D (mem_iUnion_of_mem hD hzD))
  have nZ : (C ∩ F '' (univ ×ˢ Icc a D.center)).Nonempty := by
    have ht := ju (F.symm p).1 (F.symm p).2 (hFs ▸ F.map_target hpF).2
    rw [F.right_inv hpF, axY p hp] at ht
    refine ⟨p, fq hp, F.symm p, ⟨mem_univ _, ?_⟩, F.right_inv hpF⟩
    rw [← ht]
    exact ⟨by rw [← axY p hp]; exact jG p (fq hp), le_rfl⟩
  have hcover := zWx F hla hc.2 hFs ju
    hC ko nZ
  obtain ⟨q, hqC, a9a⟩ := dTR
  obtain ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩ := hcover hqC
  rw [ju z t ⟨hla.trans_le ht.1, ht.2.trans_lt hc.2⟩] at a9a
  exact (not_lt_of_ge ht.2) a9a
end Poincare.Manifold.kG.adw
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5z
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ aau phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        (R ∩ aau phi ⁻¹' {(a : C0), (b : C0)})) :
    let q := aau phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ U ⊆ interior R ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, q x = (b : C0) - (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior N ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier N ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ N, x ∉ frontier R → q x ≠ (a : C0) → x ∈ U := by
  intro q N
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => b - A.symm (q x)
  have hW : IsOpen W := isOpen_interior.inter (A.open_target.preimage q.continuous)
  have hfc : ContinuousOn f W :=
    continuousOn_const.sub
      (A.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx.2))
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X0) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C0) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ N ↔ 0 ≤ f x) ∧ (x ∈ frontier N ↔ f x = 0) := by
    have hxR : x ∈ R := interior_subset hx.1.1
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, hs.2⟩
    have hsa : a < A.symm (q x) := by
      have h := hx.2.2
      change b - A.symm (q x) < b - a at h
      linarith
    have hmem : x ∈ N ↔ q x ∈ AddCircle.nV p a b := and_iff_right hxR
    have gdy : x ∈ N ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1, (AddCircle.ejx p) ha.le hb hsI]
      exact ⟨fun h => sub_nonneg.mpr h.2, fun h => ⟨hsa.le, sub_nonneg.mp h⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    refine ⟨gdy, ?_⟩
    change x ∈ frontier (R ∩ q ⁻¹' AddCircle.nV p a b) ↔ f x = 0
    rw [cW]
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff,
      ejy, hxR, and_false, false_or, true_and]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_left hsa.ne').symm,
      fun h => Or.inr (sub_eq_zero.mp h).symm⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := rsc e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ b - ContinuousAffineMap.id ℝ ℝ
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1.2⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C0) = (b : C0) - ((b - A.symm (q x) : ℝ) : C0)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxb
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr ajL
    obtain ⟨t, ht, htq⟩ := hx.2
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq]
      exact A.map_source htA
    have hft : f x = b - t := by
      change b - A.symm (q x) = b - t
      rw [← htq]
      exact congrArg (fun t : ℝ => b - t) (A.left_inv htA)
    have hta : a < t := lt_of_le_of_ne ht.1
      (fun h => hxb (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h.symm)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.2]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abY2
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C))) :
    ∃ (f : X → ℝ) (U : Set X), IsOpen U ∧ U ⊆ interior R ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, aT3 phi x = (b : C) - (f x : C)) ∧
      (∀ x ∈ U, x ∈ interior (wQ phi a b) ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier (wQ phi a b) ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ wQ phi a b, x ∉ frontier R →
        aT3 phi x ≠ (a : C) → x ∈ U := by
  let q := aT3 phi
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => b - A.symm (q x)
  have hW : IsOpen W :=
    ((gcL phi).mono interior_subset).isOpen_inter_preimage
      isOpen_interior A.open_target
  have hfc : ContinuousOn f W :=
    continuousOn_const.sub (A.symm.continuousOn.comp ((gcL phi).mono
      (inter_subset_left.trans interior_subset)) (fun _ hx => hx.2))
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X) (hx : x ∈ U) :
      (x ∈ wQ phi a b ↔ 0 ≤ f x) ∧
      (x ∈ frontier (wQ phi a b) ↔ f x = 0) := by
    let xR : R := ⟨x, interior_subset hx.1.1⟩
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, by linarith [hs.2]⟩
    have hsa : a < A.symm (q x) := by
      have h := hx.2.2
      change b - A.symm (q x) < b - a at h
      linarith
    have hmem : x ∈ wQ phi a b ↔ q x ∈ AddCircle.nV p a b :=
      (bw1 phi a b xR).trans (by rw [← dhQ phi xR])
    have dGK : x ∈ wQ phi a b ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1,
        (AddCircle.ejx p) ha.le hb ⟨hs.1.le, hs.2⟩]
      exact ⟨fun h => sub_nonneg.mpr h.2, fun h => ⟨hsa.le, sub_nonneg.mp h⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    have awY (t : C) : x ∈ v7 phi t ↔ q x = t :=
      (beJ phi t xR).trans (by rw [← dhQ phi xR])
    refine ⟨dGK, ?_⟩
    rw [cW]
    change ((x ∈ wQ phi a b ∧ x ∈ frontier R) ∨
      x ∈ v7 phi (a : C) ∨ x ∈ v7 phi (b : C)) ↔ f x = 0
    simp only [ejy, and_false, false_or, awY]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_left hsa.ne').symm,
      fun h => Or.inr (sub_eq_zero.mp h).symm⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := rnw e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ b - ContinuousAffineMap.id ℝ ℝ
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr (fun _ _ => rfl)
  · intro x hx
    change q x = (b : C) - (f x : C)
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C) = (b : C) - ((b - A.symm (q x) : ℝ) : C)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxa
    let xR : R := ⟨x, a7n phi a b hx⟩
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier xR.property).mpr ajL
    obtain ⟨t, ht, htq⟩ := (bw1 phi a b xR).mp hx
    have htq' : (t : C) = q x := htq.trans (dhQ phi xR).symm
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq']
      exact A.map_source htA
    have hft : f x = b - t := by
      change b - A.symm (q x) = b - t
      rw [← htq']
      exact congrArg (fun t : ℝ => b - t) (A.left_inv htA)
    have hat : a < t := lt_of_le_of_ne ht.1
      (fun h => hxa (htq'.symm.trans (congrArg (fun t : ℝ => (t : C)) h.symm)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.2]
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
noncomputable def dJ0 (phi : C(H, H)) (a b : ℝ)
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ↥(wQ phi a b ∩ frontier R) ≃ₜ
      (dJY × AddCircle.nV p a b) := by
  let E := aoO (Fin 1) (Fin 2) L
  have hB (x : R) : E x ∈ B ↔ (x : X) ∈ frontier R :=
    Set.ext_iff.mp (eja (Fin 1) (Fin 2) L) x
  let f : ↥(wQ phi a b ∩ frontier R) →
      (dJY × AddCircle.nV p a b) := fun z => by
    let x : R := ⟨z.val, a7n phi a b z.property.1⟩
    have hxB := (hB x).mpr z.property.2
    refine (⟨(aKy (E x)).1, hxB.1⟩,
      ⟨(aKy (E x)).2, ?_⟩)
    rw [← gcI phi F (E x) hxB]
    exact (bw1 phi a b x).mp z.property.1
  let g : (dJY × AddCircle.nV p a b) →
      ↥(wQ phi a b ∩ frontier R) := fun z => by
    let x := aKy.symm (z.1.val, z.2.val)
    have hxB : x ∈ B := ⟨z.1.property, mem_univ _⟩
    have bzu : aZi phi x = z.2.val := by
      rw [gcI phi F x hxB]
      exact congrArg Prod.snd (aKy.apply_symm_apply _)
    refine ⟨E.symm x, ?_, ?_⟩
    · apply (bw1 phi a b (E.symm x)).mpr
      rw [E.apply_symm_apply, bzu]
      exact z.2.property
    · apply (hB (E.symm x)).mp
      simpa only [E.apply_symm_apply] using hxB
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · intro z
    apply Subtype.ext
    change (E.symm (aKy.symm
      ((aKy (E ⟨z.val, a7n phi a b z.property.1⟩)).1,
        (aKy (E ⟨z.val, a7n phi a b z.property.1⟩)).2)) : X) = z.val
    rw [Prod.eta, aKy.symm_apply_apply, E.symm_apply_apply]
  · intro z
    apply Prod.ext <;> apply Subtype.ext
    · change (aKy
        (E (E.symm (aKy.symm (z.1.val, z.2.val))))).1 = z.1.val
      rw [E.apply_symm_apply, aKy.apply_symm_apply]
    · change (aKy
        (E (E.symm (aKy.symm (z.1.val, z.2.val))))).2 = z.2.val
      rw [E.apply_symm_apply, aKy.apply_symm_apply]
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun z : ↥(wQ phi a b ∩ frontier R) =>
        (aKy
          (E ⟨z.val, a7n phi a b z.property.1⟩)).1)
      fun_prop
    · apply Continuous.subtype_mk
      change Continuous (fun z : ↥(wQ phi a b ∩ frontier R) =>
        (aKy
          (E ⟨z.val, a7n phi a b z.property.1⟩)).2)
      fun_prop
  · apply Continuous.subtype_mk
    change Continuous (fun z : (dJY × AddCircle.nV p a b) =>
      (E.symm (aKy.symm (z.1.val, z.2.val)) : X))
    fun_prop
theorem rnD (phi : C(H, H)) (a b : ℝ)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (z : dJY × AddCircle.nV p a b) :
    ((dJ0 phi a b F).symm z : X) =
      ((aoO (Fin 1) (Fin 2) L).symm
        (aKy.symm (z.1.val, z.2.val)) : X) := rfl
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abWP
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
    (P : uY e N j) (he : j3 e N) (hN : Qc N)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    {w : ℝ} (hw : 0 < w) (o8 : w / 2 < p - w / 2)
    (H : (D ×ˢ Icc (w / 2) (p - w / 2) : Set W) ≃ₜ P.vY)
    (u : W → X)
    (hu : e5 e u (D ×ˢ Icc (w / 2) (p - w / 2)))
    (hvalue : ∀ z : (D ×ˢ Icc (w / 2) (p - w / 2) : Set W), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, w / 2) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ D, u (z, p - w / 2) = P.map (z, -(1 / 2 : ℝ))) :
    ∃ G : (D × C) ≃ₜ N,
      e5 e (P.b78 w p u) (D ×ˢ Icc 0 p) ∧
      (∀ z : D, ∀ t ∈ Icc (0 : ℝ) p,
        (G (z, (t : C)) : X) = P.b78 w p u (z, t)) ∧
      (∀ z : D, (G (z, 0) : X) = j z) ∧
      (∀ z : D, (G (z, ((w / 2 : ℝ) : C)) : X) = P.map (z, (1 / 2 : ℝ))) ∧
      ∀ z : D, (G (z, ((p - w / 2 : ℝ) : C)) : X) = P.map (z, -(1 / 2 : ℝ)) := by
  have hPL := P.roz he hw o8 u hu jG j4
  have hcover : P.wR ∪ P.vY = N := (P.a9y hN hopen).2.2.2.2.1
  have himage := P.roA hw o8 H u hvalue jG j4 hcover
  let S := (D ×ˢ Icc (0 : ℝ) p : Set W)
  have hS : Qc S := (isCompact_closedBall (0 : V2) 1).prod isCompact_Icc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let q : C(S, D × C) := {
    toFun := fun z => (⟨z.val.1, z.property.1⟩, (z.val.2 : C))
    continuous_toFun :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((AddCircle.continuous_mk' p).comp (continuous_snd.comp continuous_subtype_val)) }
  have bTD : Function.Surjective q := by
    intro x
    let t := AddCircle.equivIco p 0 x.2
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) p := by
      exact ⟨t.property.1, by simpa only [zero_add] using t.property.2.le⟩
    refine ⟨⟨((x.1 : V2), (t : ℝ)), x.1.property, ht⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact AddCircle.coe_equivIco
  let r : C(S, N) := {
    toFun := fun z => ⟨P.b78 w p u z, himage.subset ⟨z, z.property, rfl⟩⟩
    continuous_toFun :=
      (continuousOn_iff_continuous_domRestrict.mp hPL.continuousOn).subtype_mk _ }
  have g70 : Function.Surjective r := by
    intro x
    obtain ⟨z, hz, hzx⟩ := himage.symm.subset x.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  have hq : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous bTD
  have hr : Topology.IsQuotientMap r :=
    r.continuous.isClosedMap.isQuotientMap r.continuous g70
  have abD (z z' : S) : q z = q z' ↔ r z = r z' := by
    have hqeq : q z = q z' ↔ z.val.1 = z'.val.1 ∧
        ((z.val.2 : C) = (z'.val.2 : C)) := by
      constructor
      · intro h
        exact ⟨congrArg (fun x : D × C => (x.1 : V2)) h, congrArg Prod.snd h⟩
      · rintro ⟨hf, ht⟩
        exact Prod.ext (Subtype.ext hf) ht
    have hreq : r z = r z' ↔ P.b78 w p u z = P.b78 w p u z' :=
      Subtype.ext_iff
    rw [hqeq, hreq, AddCircle.coR z.property.2 z'.property.2,
      P.roB hw o8 H u hvalue jG j4 z.property z'.property]
  obtain ⟨G, hG⟩ := hq.m0y hr abD
  have oL (z : D) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) p) :
      (G (z, (t : C)) : X) = P.b78 w p u (z, t) :=
    congrArg Subtype.val (hG ⟨(z, t), z.property, ht⟩)
  refine ⟨G, hPL, oL, ?_, ?_, ?_⟩
  · intro z
    exact (oL z 0 (by norm_num)).trans (P.iZK hw o8 u z z.property).1
  · intro z
    have ht : w / 2 ∈ Icc (0 : ℝ) p := ⟨by linarith, by linarith⟩
    rw [oL z _ ht, P.dJ5 hw o8 u jG j4
      (show ((z : V2), w / 2) ∈ D ×ˢ Icc (w / 2) (p - w / 2) from
        ⟨z.property, le_rfl, o8.le⟩)]
    exact jG z z.property
  · intro z
    have ht : p - w / 2 ∈ Icc (0 : ℝ) p := ⟨by linarith, by linarith⟩
    rw [oL z _ ht, P.dJ5 hw o8 u jG j4
      (show ((z : V2), p - w / 2) ∈ D ×ˢ Icc (w / 2) (p - w / 2) from
        ⟨z.property, o8.le, le_rfl⟩)]
    exact j4 z z.property
end PoincareMT.aY.uY
end
section
open Set
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem bpG (phi : C(H, H)) (c : C) :
    v7 phi c = R ∩ aT3 phi ⁻¹' {c} := by
  ext x
  constructor
  · intro hx
    have hR := bw0 phi c hx
    exact ⟨hR, (dhQ phi ⟨x, hR⟩).trans
      ((beJ phi c ⟨x, hR⟩).mp hx)⟩
  · rintro ⟨hR, hx⟩
    exact (beJ phi c ⟨x, hR⟩).mpr
      ((dhQ phi ⟨x, hR⟩).symm.trans hx)
theorem ejh (phi : C(H, H)) (a b : ℝ) :
    wQ phi a b = R ∩ aT3 phi ⁻¹'
      AddCircle.nV (4 * 128) a b := by
  ext x
  constructor
  · intro hx
    have hR := a7n phi a b hx
    refine ⟨hR, ?_⟩
    change aT3 phi x ∈ AddCircle.nV (4 * 128) a b
    rw [dhQ phi ⟨x, hR⟩]
    exact (bw1 phi a b ⟨x, hR⟩).mp hx
  · rintro ⟨hR, hx⟩
    apply (bw1 phi a b ⟨x, hR⟩).mpr
    rwa [← dhQ phi ⟨x, hR⟩]
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Q" => aKy
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem abXJ {ι : Type*}
    {e : ι → Qa X V3} {D S : Set X}
    (b : adW e D S) (u : C(D, H))
    (boundary : C({x : D | (x : X) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X) ∈ S},
      (boundary x : C) = (Q (u x)).2)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (v : C(D, H)) (T : u.HomotopyRel v {x : D | (x : X) ∈ S}),
      (∀ (t : unitInterval) (x : D), (Q (T (t, x))).1 = (Q (u x)).1) ∧
      (∀ x : D, v x = u x ∨ v x = dJ7 lower (u x) ∨
        v x = dJ7 upper (u x)) ∧
      ∀ x : D, (Q (v x)).2 ∈ ((↑) : ℝ → C) '' Icc lower upper := by
  let : ContractibleSpace D := b.contractibleSpace
  let : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace D :=
    b.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  let f : C(D, C) := ⟨fun x => (Q (u x)).2,
    continuous_snd.comp ((Q).continuous.comp u.continuous)⟩
  obtain ⟨lift, endpoint, W, hlift, _, ao4, hrange, _⟩ :=
    AddCircle.m8Q p f
      b.kpp boundary fq lower upper horder cFa
  let v : C(D, H) := ⟨fun x => (Q).symm ((Q (u x)).1, endpoint x),
    (Q).symm.continuous.comp
      ((continuous_fst.comp ((Q).continuous.comp u.continuous)).prodMk endpoint.continuous)⟩
  let T : u.HomotopyRel v {x : D | (x : X) ∈ S} := {
    toFun := fun z => (Q).symm ((Q (u z.2)).1, W z)
    continuous_toFun := (Q).symm.continuous.comp
      ((continuous_fst.comp ((Q).continuous.comp
        (u.continuous.comp continuous_snd))).prodMk W.continuous_toFun)
    map_zero_left := by
      intro x
      rw [W.apply_zero]
      exact (Q).symm_apply_apply (u x)
    map_one_left := by intro x; rw [W.apply_one]; rfl
    prop' := by
      intro t x hx
      change (Q).symm ((Q (u x)).1, W (t, x)) = u x
      rw [W.eq_fst t hx]
      exact (Q).symm_apply_apply (u x) }
  have hv (x : D) : Q (v x) = ((Q (u x)).1, endpoint x) :=
    (Q).apply_symm_apply _
  refine ⟨v, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q ((Q).symm ((Q (u x)).1, W (t, x)))).1 = _
    rw [(Q).apply_symm_apply]
  · intro x
    by_cases nW : lift x ≤ lower
    · right; left
      apply (Q).injective
      rw [hv, roR, ao4,
        projIcc_of_le_left horder nW]
    · by_cases apz : upper ≤ lift x
      · right; right
        apply (Q).injective
        rw [hv, roR, ao4,
          projIcc_of_right_le horder apz]
      · left
        apply (Q).injective
        rw [hv, ao4, projIcc_of_mem horder
          ⟨(lt_of_not_ge nW).le, (lt_of_not_ge apz).le⟩, hlift]
        rfl
  · intro x
    rw [hv]
    exact hrange ⟨x, rfl⟩
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : V1) 1
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
noncomputable def aU9 (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : V1)‖ = 1) :
    C(C, v7 phi theta) where
  toFun c :=
    let z := (dhS phi theta F).symm ⟨(b, c), hb⟩
    ⟨z.val, z.property.1⟩
  continuous_toFun := by fun_prop
theorem abZn (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : V1)‖ = 1) (c : C) :
    (aU9 phi theta F b hb c : X) =
      ((aoO (Fin 1) (Fin 2) L).symm
        (aKy.symm ((b, c), theta)) : X) := rfl
theorem abZo (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : V1)‖ = 1) (c : C) :
    (aU9 phi theta F b hb c : X) ∈ frontier R :=
  ((dhS phi theta F).symm ⟨(b, c), hb⟩).property.2
noncomputable def abZp (phi : C(H, H)) (theta : C) :
    C(v7 phi theta, C) where
  toFun z := (aKy
    (aoO (Fin 1) (Fin 2) L
      ⟨z.val, bw0 phi theta z.property⟩)).1.2
  continuous_toFun := by fun_prop
theorem abZq (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : V1)‖ = 1) :
    Function.LeftInverse (abZp phi theta)
      (aU9 phi theta F b hb) := by
  intro c
  change (aKy (aoO (Fin 1) (Fin 2) L
    ((aoO (Fin 1) (Fin 2) L).symm
      (aKy.symm ((b, c), theta))))).1.2 = c
  rw [Homeomorph.apply_symm_apply, aKy.apply_symm_apply]
theorem abUN (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : V1)‖ = 1) (c : C) :
    Function.Injective (FundamentalGroup.map (aU9 phi theta F b hb) c) :=
  FundamentalGroup.dJ2 _ _
    (abZq phi theta F b hb) c
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "D" => closedBall (0 : V1) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abVp (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (x : ↥(v7 phi theta ∩ frontier R)) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(v7 phi theta ∩ frontier R), X)) x) := by
  let S : Set D := {a | ‖(a : V1)‖ = 1}
  let : Finite S := (rpv (ι := Fin 1) (by simp)).to_subtype
  let E : dJY ≃ₜ (S × C) := {
    toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
    invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let q : ↥(v7 phi theta ∩ frontier R) ≃ₜ (S × C) :=
    (dhS phi theta F).trans E
  let r : C(X, C) := ⟨fun y => aHc (Fin 2) y.2 0,
    (continuous_apply 0).comp
      ((aHc (Fin 2)).continuous.comp continuous_snd)⟩
  let i : C(↥(v7 phi theta ∩ frontier R), X) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hq : Function.Injective (FundamentalGroup.map ⟨q, q.continuous⟩ x) :=
    FundamentalGroup.dJ2 ⟨q, q.continuous⟩
      ⟨q.symm, q.symm.continuous⟩ q.symm_apply_apply x
  intro a b hab
  apply hq
  apply FundamentalGroup.abZv (q x)
  have hc := FundamentalGroup.map_comp_apply ⟨q, q.continuous⟩
    (⟨Prod.snd, continuous_snd⟩ : C(S × C, C)) x
  have hr : FundamentalGroup.map (r.comp i) x a =
      FundamentalGroup.map (r.comp i) x b := by
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    exact congrArg (FundamentalGroup.map r (i x)) hab
  exact (hc a).symm.trans (hr.trans (hc b))
end PoincareMT.aY.acr
end
section
open Set amA
namespace PoincareMT.aY.acr
private def m84
    {X : Type*} [Qb X] {R A : Set X} (hAR : A ⊆ R) :
    ((Subtype.val : R → X) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hAR x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
theorem abYM
    {X : Type*} [MetricSpace X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcompact : Qc (N ∩ M))
    (hNp : IsPathConnected N) (hMs : IsSimplyConnected M)
    (hWp : IsPathConnected (N ∩ M)) (b : ↥(N ∩ M))
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : N ∩ M ⊆ N)) b))
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a) :
    IsSimplyConnected (N ∪ M) := by
  let R := N ∪ M
  let P : Set R := (Subtype.val : R → X) ⁻¹' N
  let Q : Set R := (Subtype.val : R → X) ⁻¹' M
  let HP : P ≃ₜ N := m84 subset_union_left
  let HQ : Q ≃ₜ M := m84 subset_union_right
  let HB : ↥(P ∩ Q) ≃ₜ ↥(N ∩ M) :=
    m84 (inter_subset_left.trans subset_union_left)
  have hP : IsClosed P := hN.preimage continuous_subtype_val
  have hQ : IsClosed Q := hM.preimage continuous_subtype_val
  have hcover : P ∪ Q = univ := by
    ext x
    exact iff_true_intro x.property
  have bBP : Qc (P ∩ Q) := by
    let : CompactSpace ↥(N ∩ M) := isCompact_iff_compactSpace.mp hcompact
    let : CompactSpace ↥(P ∩ Q) := HB.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hPp : IsPathConnected P := by
    let : PathConnectedSpace N := isPathConnected_iff_pathConnectedSpace.mp hNp
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (gc5 HP.symm.toHomotopyEquiv)
  have hQs : IsSimplyConnected Q := by
    let : SimplyConnectedSpace M := hMs
    exact HQ.toHomotopyEquiv.simplyConnectedSpace
  have hW' : IsPathConnected (P ∩ Q) := by
    let : PathConnectedSpace ↥(N ∩ M) := isPathConnected_iff_pathConnectedSpace.mp hWp
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (gc5 HB.symm.toHomotopyEquiv)
  have m79 : ∀ x : ↥(P ∩ Q),
      ∃ c : Qa (↥(P ∩ Q) × Ico (0 : ℝ) 1) P,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a := by
    intro x
    obtain ⟨c, hx, hc⟩ := cE8 (HB x)
    let D := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨(D.transOpenPartialHomeomorph c).transHomeomorph HP.symm, hx, ?_⟩
    intro a ha
    change HP.symm (c (aeM (HB a))) = Set.inclusion inter_subset_left a
    rw [hc (HB a) ha]
    rfl
  have m8a : ∀ x : ↥(P ∩ Q),
      ∃ c : Qa (↥(P ∩ Q) × Ico (0 : ℝ) 1) Q,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a := by
    intro x
    obtain ⟨c, hx, hc⟩ := cWQ (HB x)
    let D := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨(D.transOpenPartialHomeomorph c).transHomeomorph HQ.symm, hx, ?_⟩
    intro a ha
    change HQ.symm (c (aeM (HB a))) = Set.inclusion inter_subset_right a
    rw [hc (HB a) ha]
    rfl
  let b' : ↥(P ∩ Q) := HB.symm b
  have abYN : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : P ∩ Q ⊆ P)) b') := by
    let bP : P := ContinuousMap.inclusion (inter_subset_left : P ∩ Q ⊆ P) b'
    intro a
    obtain ⟨z, hz⟩ := dhW (FundamentalGroup.map (⟨HP, HP.continuous⟩ : C(P, N)) bP a)
    obtain ⟨d, hd⟩ := (FundamentalGroup.dgG HB.toHomotopyEquiv b').2 z
    refine ⟨d, ?_⟩
    apply (FundamentalGroup.dgG HP.toHomotopyEquiv bP).1
    change FundamentalGroup.map (⟨HP, HP.continuous⟩ : C(P, N))
      (ContinuousMap.inclusion (inter_subset_left : P ∩ Q ⊆ P) b')
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : P ∩ Q ⊆ P)) b' d) = _
    rw [← FundamentalGroup.map_comp_apply]
    change FundamentalGroup.map ((ContinuousMap.inclusion (inter_subset_left : N ∩ M ⊆ N)).comp
      (⟨HB, HB.continuous⟩ : C(↥(P ∩ Q), ↥(N ∩ M)))) b' d = _
    rw [FundamentalGroup.map_comp_apply]
    exact (congrArg (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : N ∩ M ⊆ N)) b) hd).trans hz
  exact abYH hP hQ hcover bBP
    hPp hQs hW' b' abYN m79 m8a
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBu {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∃ r : ℝ, 0 < r ∧ 2 * r < delta ∧ r < eta / 4 ∧
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0))) ∧
                      ∀ t : unitInterval,
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)} := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let f := q5 phi
  let Q := afz.trans ahg
  let q := rG phi
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, acg⟩ :=
    acBy e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv, hsource⟩ := acg U0 hU0 dJF
  let r : ℝ := min (delta / 4) (eta / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have afBy : r ≤ delta / 4 := min_le_left _ _
  have boA : r ≤ eta / 8 := min_le_right _ _
  have oT : 2 * r < delta := by linarith
  have acBz : r < eta / 4 := by linarith
  have acBA : r < eta := by linarith
  obtain ⟨D, w, G, asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA⟩ := hsource r hr oT
  have b9Q : delta ≤ 1 := by linarith
  have hsub : L.space ×ˢ Icc (-delta) delta ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, (neg_le_neg b9Q).trans hz.2.1, hz.2.2.trans b9Q⟩
  have kH : ∀ z ∈ L.space ×ˢ Icc (-delta) delta,
      q (c z) ∈ AddCircle.nV (4 * 16) a b ↔ 0 ≤ z.2 := by
    intro z hz
    exact (hmarks ⟨z, hsub hz⟩).2.1
  have f76 : ∀ z ∈ L.space ×ˢ Icc (-delta) delta,
      q (c z) ∈ ({(a : C0), (b : C0)} : Set C0) ↔ z.2 = 0 := by
    intro z hz
    have h := (hmarks ⟨z, hsub hz⟩).1
    rw [cW] at h
    exact h
  have ao2 := AddCircle.acir (4 * (16 : ℝ))
    jh hdelta.le din csp aam hr.le acBA
    (q.continuous.comp_continuousOn (hc.continuousOn.mono hsub)) hcA kH f76
  have agL (t : unitInterval) (y : X0) :
      (Q (G (t, y))).2 = q (D (t, y)) + (w (t, y) : C0) := by
    rw [bsS t y]
    have h := congrArg (fun z : (C0 × C0) × C0 => z.2)
      (fyi (w (t, y)) (f (D (t, y))))
    change (Q (bzv (w (t, y), f (D (t, y))))).2 =
      (Q (f (D (t, y)))).2 + (w (t, y) : C0) at h
    have hfq : (Q (f (D (t, y)))).2 = q (D (t, y)) :=
      bw3 phi (D (t, y))
    rw [hfq] at h
    exact h
  have hpoint (t : unitInterval) (y : X0) :
      ((Q (G (t, y))).2 = (a : C0) ↔ q y = (a : C0)) ∧
      ((Q (G (t, y))).2 = (b : C0) ↔ q y = (b : C0)) := by
    by_cases hy : y ∈ c '' (L.space ×ˢ Icc (-delta) delta)
    · obtain ⟨z, hz, rfl⟩ := hy
      simp only [agL, cFk t z hz, cM9 t z hz]
      have clt := ao2 (t : ℝ) t.property z hz
      simp only [Function.comp_apply, q] at clt ⊢
      by_cases zW : rG phi (c (z.1, 0)) = (a : C0)
      · simpa only [if_pos zW] using clt
      · simpa only [if_neg zW] using clt
    · have hout : y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) := by
        rintro ⟨z, hz, hzy⟩
        apply hy
        exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, hzy⟩
      have hnormal : (Q (G (t, y))).2 = q y := by
        rw [a7m t y hout]
        exact bw3 phi y
      simpa only [hnormal] using
        (show (q y = (a : C0) ↔ q y = (a : C0)) ∧
          (q y = (b : C0) ↔ q y = (b : C0)) from ⟨Iff.rfl, Iff.rfl⟩)
  refine ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, acBz, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ?_⟩
  intro t
  constructor
  · ext y
    exact (hpoint t y).1
  · ext y
    exact (hpoint t y).2
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczc
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {S K L : Set P2} {old g : P2 → X} {τ : C3 → X} {R : Set X}
    (c : Bool → P2 → P2)
    (hc : ∀ i, ContinuousOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hci : ∀ i, InjOn (c i) source)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ old ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (H : Sq ≃ₜ K) (hL : IsClosed L) (hKS : K ⊆ S) (hKL : Disjoint K L)
    (hcover : (c false '' source ∪ c true '' source) ∪ (K ∪ L) = S)
    (sign : Bool → Bool)
    (kS : ∀ i, K ∩ (c i '' source) = c i '' arm (adl (sign i)))
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true)))
    {f : Fin 2 → P2 → X} (C : bjV f g)
    (hval : ∀ z : Sq, f 0 z = old (H z))
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)})
    (hS : Qc S) (hold : ContinuousOn old S)
    (hg : ContinuousOn g (m9 8 1))
    (hG : Qc (aac old S))
    (p : aac old S → aac old S) (hp : Continuous p)
    (hvalue : ∀ x, old (p x) = old x) (hfree : ∀ x, (p x : P2) ≠ x)
    (hunique : ∀ (x : aac old S) (y : P2), y ∈ S →
      old x = old y → (x : P2) ≠ y → y = (p x : P2))
    (mD : ∀ x ∈ S, ∀ y ∈ S, old x = old y → x ≠ y →
      Nonempty (arZ e old S R x y)) :
    Qc (aac g (m9 8 1)) ∧
      (∀ x ∈ m9 8 1, ∀ y ∈ m9 8 1, ∀ z ∈ m9 8 1,
        g x = g y → g x = g z → x ≠ y → x ≠ z → y = z) ∧
      (∀ x ∈ m9 8 1, ∀ y ∈ m9 8 1, g x = g y → x ≠ y →
        Nonempty (arZ e g (m9 8 1) R x y)) ∧
      IsLocallyInjective (fun x : m9 8 1 ↦ g x) := by
  have hK : IsClosed K := by
    let : CompactSpace Sq := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    let : CompactSpace K := H.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  obtain ⟨hcompact, aczJ⟩ := C.aczs H hKS hK hG p hp
    hvalue hfree hunique hval aEM
  have z8 := aczK c hc hcS hci hdis hτ h0 h1
    kL H hL hKS hKL hcover sign kS hleft hright C hval aEM
      hS hold hg p hunique mD
  exact ⟨hcompact, aczJ, z8, iSM
    hcompact.isClosed (fun x hx y hy hne hxy ↦ z8 x hx y hy hxy hne)⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acpU
    {X ι B : Type*} [MetricSpace X]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qa X V3} {R S A T Z : Set X}
    (s : oG e S) (hR : Qc R) (he : j3 e R)
    (hSR : S ⊆ interior R)
    (j : P2 → X) (hj : e5 e j D) (hji : InjOn j D)
    (hjS : MapsTo j D S) (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hja : Disjoint (j '' Rim) A) (hjZ : Disjoint (j '' D) Z)
    (hjT : ∀ x ∈ D, j x ∈ T ↔ x ∈ Rim)
    (p : B × J → X) (hp : Continuous p)
    (hp0 : ∀ b, p (b,⟨0,by norm_num⟩) ∈ j '' ball (0 : P2) 1)
    (kZ : ∀ z, p z ∈ S ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ S ∪ range p ∪ Z) :
    ∃ k : P2 → X, e5 e k D ∧ InjOn k D ∧
      MapsTo k D (interior R) ∧ EqOn k j Rim ∧
      Disjoint (k '' D) A ∧ (∀ x ∈ D, k x ∈ T ↔ x ∈ Rim) := by
  classical
  obtain ⟨b,hb,hbi,hbR,hb0,hbS,_,dmK⟩ :=
    s.qRM hR he hSR isOpen_univ (subset_univ S) j hj hji hjS
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : D × I → X := fun z => b ((z.1 : P2),(z.2 : ℝ))
  have hfc : Continuous f := hb.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  have hfi : Function.Injective f := by
    intro z w hzw
    have h := hbi ⟨z.1.property,z.2.property⟩ ⟨w.1.property,w.2.property⟩ hzw
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let H := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorph
  have hK : range f = b '' (D ×ˢ I) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨((z.1 : P2),(z.2 : ℝ)),⟨z.1.property,z.2.property⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(⟨z.1,hz.1⟩,⟨z.2,hz.2⟩),rfl⟩
  have hzero (z : D × I) : (H z : X) ∈ S ↔ (z.2 : ℝ) = 0 :=
    hbS _ ⟨z.1.property,z.2.property⟩
  have hpO (q : B) : p (q,⟨0,by norm_num⟩) ∈ interior (range f) := by
    obtain ⟨x,hx,hxval⟩ := hp0 q
    rw [hK,dmK]
    refine ⟨(x,0),⟨hx,by norm_num⟩,?_⟩
    exact (hb0 x (ball_subset_closedBall hx)).trans hxval
  obtain ⟨δ,positive,hδ,aqE,kO⟩ :=
    rzI H isOpen_interior interior_subset
      hzero p hp hpO kZ isCompact_univ hZ
      (fun x _ => Set.disjoint_left.mp hjZ
        ⟨x,x.property,(hb0 x x.property).symm⟩) hcover
  have hd : c8 P2 D Rim := by
    have h := alF.b22 (show (0 : ℝ) < 1 by norm_num)
    have hbase : alF.base 1 = D := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have cW := h.aGR rfl
    rw [hbase,frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase,←cW] at h
  let contact := D ∩ j ⁻¹' A
  have kS : Qc contact := hd.isCompact.of_isClosed_subset
    (hj.continuousOn.preimage_isClosed_of_isClosed hd.isCompact.isClosed hA) inter_subset_left
  have acpV : contact ⊆ D \ Rim := by
    intro x hx
    exact ⟨hx.1,fun hr => Set.disjoint_left.mp hja ⟨x,hr,rfl⟩ hx.2⟩
  obtain ⟨w,Q,hw,hQ,hQD,hCQ,a8M,ar3,ara⟩ :=
    acpN hd kS acpV (by norm_num : (0 : ℝ) < 1)
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let g : Q × I → X := fun z => b ((z.1 : P2),(z.2 : ℝ))
  have hg : Continuous g := hb.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    (fun z => ⟨(hQD z.1.property).1,z.2.property⟩)
  obtain ⟨r,hr,_,aG1⟩ := hg.ciJ hT.isOpen_compl (by
    intro x
    change b ((x : P2),0) ∉ T
    rw [hb0 x (hQD x.property).1]
    exact fun h => (hQD x.property).2 ((hjT x (hQD x.property).1).mp h))
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : ε ≤ r := min_le_right _ _
  let v : P2 → ℝ := fun x => if positive then -(ε * w x) else ε * w x
  have hv : fF v D := by
    cases positive
    · exact (hw.postcomp (ε • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
    · exact (hw.postcomp ((-ε) • ContinuousAffineMap.id ℝ ℝ)).congr
        (fun x _ => by simp [v])
  have dAY (x : P2) (hx : x ∈ D) : |v x| ≤ ε := by
    have hwx := a8M x hx
    have hmul : 0 ≤ ε * w x := mul_nonneg hε.le hwx.1
    have hle : ε * w x ≤ ε := by nlinarith [hwx.2]
    cases positive <;> simp only [v,Bool.false_eq_true,reduceIte,abs_neg,
      abs_of_nonneg hmul] <;> exact hle
  have hvI (x : P2) (hx : x ∈ D) : v x ∈ I := by
    have hh := abs_le.mp (dAY x hx)
    constructor <;> linarith
  have hv0 (x : P2) (hx : x ∈ D \ Q) : v x = 0 := by
    simp only [v,ara x hx,mul_zero,neg_zero,ite_self]
  obtain ⟨L,hL,hLD,_⟩ := hw
  have hid : fF (id : P2 → P2) D :=
    ⟨L,hL,hLD,L.wY (ContinuousAffineMap.id ℝ P2)⟩
  have r7 := hid.prod_mk hv
  let k : P2 → X := fun x => b (x,v x)
  have hk : e5 e k D := by
    rw [←hLD]
    exact hb.afH L hL (hLD.symm ▸ r7)
      (fun x hx => ⟨hLD.subset hx,hvI x (hLD.subset hx)⟩)
  have hki : InjOn k D := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hbi ⟨hx,hvI x hx⟩ ⟨hy,hvI y hy⟩ hxy)
  have brK (x : P2) (hx : x ∈ Rim) : k x = j x := by
    have hxD := sphere_subset_closedBall hx
    change b (x,v x) = j x
    rw [hv0 x ⟨hxD,fun hq => (hQD hq).2 hx⟩,hb0 x hxD]
  refine ⟨k,hk,hki,fun x hx => (hbR ⟨hx,hvI x hx⟩).2,brK,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    by_cases aiL : w x = 0
    · have hvx : v x = 0 := by simp only [v,aiL,mul_zero,neg_zero,ite_self]
      have hjx : j x ∈ A := by simpa only [k,hvx,hb0 x hx] using hy
      exact (ne_of_gt (ar3 x ⟨hx,hjx⟩)) aiL
    · apply kO ⟨x,hx⟩ (mem_univ _) ⟨v x,hvI x hx⟩ _ hy
      have hwp : 0 < w x := lt_of_le_of_ne (a8M x hx).1 (Ne.symm aiL)
      have hm : 0 < ε * w x := mul_pos hε hwp
      have eCe : ε * w x ≤ δ := by nlinarith [(a8M x hx).2]
      cases positive <;> simp only [v,Bool.false_eq_true,reduceIte]
      · exact ⟨hm,eCe⟩
      · exact ⟨by linarith,by linarith⟩
  · intro x hx
    constructor
    · intro hkt
      by_cases hxQ : x ∈ Q
      · exact False.elim (aG1 ⟨x,hxQ⟩ ⟨v x,hvI x hx⟩
          ((dAY x hx).trans hεr) hkt)
      · have hvx := hv0 x ⟨hx,hxQ⟩
        have hjx : j x ∈ T := by simpa only [k,hvx,hb0 x hx] using hkt
        exact (hjT x hx).mp hjx
    · intro hxR
      rw [brK x hxR]
      exact (hjT x hx).mpr hxR
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acsf
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (k9 : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e S K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGQ : G.space ⊆ Q.target)
    (hGt : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (dQ : X ≃ₜ X) {W : Set X} (hW : IsOpen W)
    (cLK : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W)
    (hagree : dQ '' S ∩ W = S ∩ W)
    (aar : Q.symm '' G.space = dQ '' S ∩ (g '' convexHull ℝ (s : Set E))) :
    ∀ w : G.vertices,
      (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1 := by
  classical
  have himage : A '' convexHull ℝ (s : Set E) = convexHull ℝ (A '' (s : Set E)) :=
    A.toAffineMap.image_convexHull _
  intro w hw
  have hwG : (w : V3) ∈ G.space := G.vertices_subset_space w.property
  have hwQ : (w : V3) ∈ Q.target := hGQ hwG
  have chA : (w : V3) ∈ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
    rw [← closure_sdiff_intrinsicInterior]
    exact ⟨subset_closure (hGt hwG), hw⟩
  obtain ⟨a, ha, has, ha2, _, _, dHW⟩ :=
    kcK K g hgi hs hs3 Q A hmap hA chA
  have hyW : Q.symm w ∈ W := cLK a ha has ha2 dHW
  have f59 : Q.symm w ∈ dQ '' S := (aar.subset ⟨w, hwG, rfl⟩).1
  have hyS : Q.symm w ∈ S := (hagree.subset ⟨f59, hyW⟩).1
  have hlocal : ∀ᶠ x in 𝓝 (w : V3), x ∈ G.space ↔
      x ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) := by
    have hU : IsOpen (Q.target ∩ Q.symm ⁻¹' W) := Q.symm.isOpen_inter_preimage hW
    filter_upwards [hU.mem_nhds ⟨hwQ, hyW⟩] with x hxU
    constructor
    · intro hxG
      have f6t : Q.symm x ∈ dQ '' S := (aar.subset ⟨x, hxG, rfl⟩).1
      have hxS : Q.symm x ∈ S := (hagree.subset ⟨f6t, hxU.2⟩).1
      exact ⟨⟨Q.symm x, ⟨hxS, Q.map_target hxU.1⟩, Q.right_inv hxU.1⟩, hGt hxG⟩
    · rintro ⟨⟨y, ⟨hyS, hyQ⟩, hyx⟩, hxt⟩
      have hxS : Q.symm x ∈ S := by rw [← hyx, Q.left_inv hyQ]; exact hyS
      have f6t : Q.symm x ∈ dQ '' S := (hagree.symm.subset ⟨hxS, hxU.2⟩).1
      obtain ⟨v, hv, hvx⟩ := himage.symm.subset hxt
      have mF1 : Q (g v) = x := (hA hv).trans hvx
      have hgv : g v = Q.symm x := (Q.left_inv (hmap hv)).symm.trans (congrArg Q.symm mF1)
      obtain ⟨z, hzG, hzx⟩ := aar.symm.subset ⟨f6t, v, hv, hgv⟩
      exact Q.symm.injOn (hGQ hzG) hxU.1 hzx ▸ hzG
  have hmarked : Q (Q.symm w) ∈ G.vertices := by rw [Q.right_inv hwQ]; exact w.property
  have hdegree := (k9 a ha has ha2).qQr
      cW5 hs hs3 has ha2
      hgi hSV ⟨hyS, dHW⟩ Q hQ A hmap hA G hG hmarked
      (by simpa only [Q.right_inv hwQ] using hlocal)
  simpa only [Q.right_inv hwQ] using hdegree
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem ryh
    {E Q : Set P2} {c : P2 → P2} {t v : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : v = -1 ∨ v = 1)
    (htrace : ∀ p ∈ source, c p ∈ Q ↔ p.1 = t)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    (E ∩ Q) ∩ (c '' arm v) = {c (t,v)} := by
  have hvI : v ∈ Icc (-1 : ℝ) 1 := by rcases hv with rfl|rfl <;> norm_num
  ext x
  constructor
  · rintro ⟨⟨_,hxQ⟩,⟨p,hp,rfl⟩⟩
    have hpS : p ∈ source := ⟨hp.1,(hp.2 : p.2 = v) ▸ hvI⟩
    exact congrArg c (Prod.ext ((htrace p hpS).mp hxQ) hp.2)
  · rintro rfl
    have hp : (t,v) ∈ arm (-1) ∪ arm 1 :=
      hv.elim (fun h => Or.inl ⟨ht,h⟩) (fun h => Or.inr ⟨ht,h⟩)
    exact ⟨⟨(kS.symm.subset ⟨(t,v),hp,rfl⟩).1,
      (htrace (t,v) ⟨ht,hvI⟩).mpr rfl⟩,⟨(t,v),⟨ht,rfl⟩,rfl⟩⟩
theorem acl9
    {c : P2 → P2} (hc : fF c source) (hci : InjOn c source)
    {v : ℝ} (hv : v = -1 ∨ v = 1) :
    c8 ℝ (c '' arm v) {c (0,v),c (1,v)} := by
  have hsub : arm v ⊆ source := by
    rintro p ⟨hp,hq⟩
    refine ⟨hp,?_⟩
    rw [show p.2 = v from hq]
    rcases hv with rfl|rfl <;> norm_num
  simpa only [image_pair] using (cVw v).1.aqT hc hsub hci
theorem acma
    {c : P2 → P2} (hci : InjOn c source) :
    Disjoint (c '' arm (-1)) (c '' arm 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
  have hpS : p ∈ source := ⟨hp.1,by rw [show p.2 = -1 from hp.2]; norm_num⟩
  have hqS : q ∈ source := ⟨hq.1,by rw [show q.2 = 1 from hq.2]; norm_num⟩
  have hh := congrArg Prod.snd (hci hqS hpS hqp)
  have hm : p.2 = -1 := hp.2
  have hp' : q.2 = 1 := hq.2
  linarith
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open dO dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciy
    {X : Type*} [Qb X]
    (H : C(unitInterval × unitInterval, X)) (hclosed : ∀ t, H (t, 0) = H (t, 1)) :
    ∃ F : C(unitInterval × Q2, X),
      ∀ t s : unitInterval, F (t, acZ s) = H (t, s) := by
  let flip : C(unitInterval × unitInterval, X) := H.comp ⟨Prod.swap, continuous_swap⟩
  let p : Path (flip.curry 0) (flip.curry 0) :=
    { toFun := flip.curry
      continuous_toFun := flip.curry.continuous
      source' := rfl
      target' := by
        apply ContinuousMap.ext
        intro t
        exact (hclosed t).symm }
  obtain ⟨g, hg⟩ := iSq p
  refine ⟨g.uncurry.comp ⟨Prod.swap, continuous_swap⟩, ?_⟩
  intro t s
  change g (acZ s) t = H (t, s)
  rw [hg]
  rfl
theorem aciz
    {E₀ E₁ X : Type*}
    [Qb E₀] [Qb E₁] [Qb X]
    (i₀ : C(E₀, X)) (i₁ : C(E₁, X)) (e₀ : E₀) (e₁ : E₁)
    (k : Path (i₀ e₀) (i₁ e₁))
    (hc : (FundamentalGroup.map i₀ e₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
        (FundamentalGroup.map i₁ e₁)).range)
    (alpha : Path e₀ e₀) :
    ∃ n : ℕ, 0 < n ∧ ∃ (beta : Path e₁ e₁) (f : C(source, X)),
      (∀ s : unitInterval, f (cylinder (0, acZ s)) =
        i₀ (cW0 alpha n s)) ∧
      (∀ s : unitInterval, f (cylinder (1, acZ s)) = i₁ (beta s)) := by
  obtain ⟨n, hn, beta, aam⟩ :=
    rq7 i₀ i₁ e₀ e₁ k hc alpha
  obtain ⟨H⟩ := acix
    ((cW0 alpha n).map i₀.continuous) (beta.map i₁.continuous) k aam
  obtain ⟨F, hF⟩ := aciy H.toHomotopy.toContinuousMap
    (fun t => H.prop t)
  let f : C(source, X) := F.comp ⟨cylinder.symm, cylinder.symm.continuous⟩
  refine ⟨n, hn, beta, f, ?_, ?_⟩
  · intro s
    change F (cylinder.symm (cylinder (0, acZ s))) = _
    rw [cylinder.symm_apply_apply, hF]
    exact H.apply_zero s
  · intro s
    change F (cylinder.symm (cylinder (1, acZ s))) = _
    rw [cylinder.symm_apply_apply, hF]
    exact H.apply_one s
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acGD
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {N F : Set X}
    (s : Finset N) (K : SimplicialComplex ℝ (s → ℝ × V3)) (hK : K.faces.Finite)
    (g : (s → ℝ × V3) → X) (u : X → (s → ℝ × V3))
    (hu : Continuous u) (hui : InjOn u N)
    (cEn : ∀ i, k7 (u ∘ (e i).symm) (e i).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (yQ : ∀ z ∈ K.space, u (g z) = z)
    (himage : g '' K.space = F) (hne : F.Nonempty)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ t ∈ K.faces, t.card = 2 →
      let n := {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard
      n = 1 ∨ n = 2) :
    Nonempty (arQ e N F) := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  let S (C : K.lJ.pZ.ConnectedComponent) : Set X :=
    g '' (K.abX C).space
  have hsub (C : K.lJ.pZ.ConnectedComponent) :
      (K.abX C).space ⊆ K.space :=
    SimplicialComplex.zV (K.aqj C)
  have hfinite (C : K.lJ.pZ.ConnectedComponent) :
      (K.abX C).faces.Finite := hK.subset (K.aqj C)
  have hcompact (C : K.lJ.pZ.ConnectedComponent) : IsCompact (S C) :=
    ((K.abX C).adC (hfinite C)).image_of_continuousOn
      (hg.continuousOn.mono (hsub C))
  have hconn (C : K.lJ.pZ.ConnectedComponent) : IsConnected (S C) :=
    (K.bD4 C).isConnected.image g
      (hg.continuousOn.mono (hsub C))
  have hdisjoint : Pairwise fun C D => Disjoint (S C) (S D) := by
    intro C D hCD
    apply disjoint_left.mpr
    rintro x ⟨v, hv, hvx⟩ ⟨w, hw, hwx⟩
    have hvw := hgi (hsub C hv) (hsub D hw) (hvx.trans hwx.symm)
    exact disjoint_left.mp (K.c4W hCD)
      hv (hvw.symm ▸ hw)
  have hunion : (⋃ C, S C) = F := by
    change (⋃ C, g '' (K.abX C).space) = F
    rw [← image_iUnion, K.eCq, himage]
  have hF : IsClosed F := by
    rw [← himage]
    exact ((K.adC hK).image_of_continuousOn hg.continuousOn).isClosed
  obtain ⟨n, pick, hn, aeG, aqt⟩ :=
    rht S (fun C => (hcompact C).isClosed)
      hconn hdisjoint isClosed_empty hF (empty_disjoint F)
      (hunion.trans (empty_union F).symm) hne
  obtain ⟨r, hr⟩ := K.accd hK hpure abz k9
  refine ⟨{
    vertices := s
    coordinates := u
    complex := K
    map := g
    count := n
    pick := pick
    components := fun i => S (pick i)
    residual := fun i => r (pick i)
    i0v := hu
    cwB := hui
    c4K := cEn
    finite := hK
    dimension := ?_
    pl := hg
    injective := hgi
    inverse := yQ
    positive := hn
    images := fun _ => rfl
    cover := aeG
    disjoint := fun _ _ hij => hdisjoint (fun h => hij (pick.injective h))
    component := ?_
    euler := fun i => (hr (pick i)).1
    kpL := ?_
  }⟩
  · intro t ht
    obtain ⟨q, _, hqc, htq⟩ := hpure t ht
    exact (Finset.card_le_card htq).trans_eq hqc
  · intro i
    exact ⟨hcompact (pick i), hconn (pick i),
      fun _ hx => aeG.subset (mem_iUnion.mpr ⟨i, hx⟩), aqt i⟩
  · intro i hz
    obtain ⟨H, hH⟩ := (hr (pick i)).2.2 hz
    have hcv : Convex ℝ (aoI.aqr 1) := by
      rw [aoI.cMe]
      simp only [ofPred_forall]
      exact convex_iInter fun j => (convex_Iic 0).affine_preimage (aoI.ci2 1 j)
    have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp [Module.finrank_prod]
    obtain ⟨b, hb⟩ := hH.gU5
      (aoI.cMf (Or.inl rfl)) hcv
      (aoI.c43 (h := 1) (Or.inl rfl)) hdim
    exact eBz K hg hgi (hsub (pick i)) b hb
theorem kqa
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : Qc (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : Qc S) (hne : S.Nonempty)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
    Nonempty (arQ e univ S) := by
  classical
  obtain ⟨s, F, K, B, g, hF, hFi, akw, hK, _, _, _, _, hg, hgi,
    hinv, himage, hpure, k9, abz⟩ :=
    naf e hX he hS hlocal
  apply acGD s K hK g F hF hFi.injOn akw
    hg hgi hinv himage hne hpure abz
  intro t ht htc
  dsimp only
  rw [k9 t ht htc]
  split_ifs <;> simp
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem acGC (P : uY e R j)
    {a : ℝ} (o8 : a / 2 < p - a / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    P.cju a '' aWM (a / 2) (p - a / 2) =
      (aFE '' (Q ×ˢ Icc (a / 2) (p - a / 2))) ∪
        P.agy := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ayS | hcap
    · exact Or.inl ⟨z, ayS, (P.gdS o8 hmark z ayS.1).symm⟩
    · have ht : z.2 = a / 2 ∨ z.2 = p - a / 2 := hcap.2
      apply Or.inr
      rcases ht with ht | ht
      · have hz' : z = (z.1, a / 2) := Prod.ext rfl ht
        refine ⟨(z.1, (1 / 2 : ℝ)), ⟨hcap.1, by simp⟩, ?_⟩
        rw [hz', P.eEI]
      · have hz' : z = (z.1, p - a / 2) := Prod.ext rfl ht
        refine ⟨(z.1, -(1 / 2 : ℝ)), ⟨hcap.1, by simp⟩, ?_⟩
        rw [hz', P.eEJ o8]
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, Or.inl hz, P.gdS o8 hmark z hz.1⟩
    · have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := hz.2
      rcases ht with ht | ht
      · refine ⟨(z.1, p - a / 2), Or.inr ⟨hz.1, by simp⟩, ?_⟩
        rw [P.eEJ o8]
        exact congrArg P.map (Prod.ext rfl ht.symm)
      · refine ⟨(z.1, a / 2), Or.inr ⟨hz.1, by simp⟩, ?_⟩
        rw [P.eEI]
        exact congrArg P.map (Prod.ext rfl ht.symm)
theorem acGp (P : uY e R j)
    (hR : Qc R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a : ℝ} (ha : 0 < a) (a8q : a ≤ 1 / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    P.cju a '' aWM (a / 2) (p - a / 2) =
      frontier P.vY := by
  let : T2Space T := a4X.isEmbedding.t2Space
  have o8 : a / 2 < p - a / 2 := by norm_num at a8q ⊢; linarith
  rw [P.acGC o8 hmark,
    P.rwl ha a8q hmark,
    (P.a9y hR hopen).2.2.1]
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem ktV (P : uY e R j)
    {a : ℝ} (o8 : a / 2 < p - a / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (z : E) (hz : z ∈ aWM (a / 2) (p - a / 2)) :
    P.cju a z ∈ frontier R ↔ z.1 ∈ Q := by
  rcases hz with ayS | hcap
  · rw [P.gdS o8 hmark z ayS.1]
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    change (z.1 ∈ Q ∧ True) ↔ z.1 ∈ Q
    simp only [and_true]
  · have ht : z.2 = a / 2 ∨ z.2 = p - a / 2 := hcap.2
    rcases ht with ht | ht
    · have hz' : z = (z.1, a / 2) := Prod.ext rfl ht
      rw [hz', P.eEI]
      exact P.proper (z.1, (1 / 2 : ℝ)) ⟨hcap.1, by norm_num⟩
    · have hz' : z = (z.1, p - a / 2) := Prod.ext rfl ht
      rw [hz', P.eEJ o8]
      exact P.proper (z.1, -(1 / 2 : ℝ)) ⟨hcap.1, by norm_num⟩
private theorem acGw (P : uY e R j)
    {a : ℝ} (o8 : a / 2 < p - a / 2) :
    InjOn (P.cju a)
      (D ×ˢ ({a / 2, p - a / 2} : Set ℝ)) := by
  intro z hz w hw heq
  have hzt : z.2 = a / 2 ∨ z.2 = p - a / 2 := hz.2
  have hwt : w.2 = a / 2 ∨ w.2 = p - a / 2 := hw.2
  have eVD : (z.1, (1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hz.1, by norm_num⟩
  have gcS : (z.1, -(1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hz.1, by norm_num⟩
  have iZG : (w.1, (1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hw.1, by norm_num⟩
  have gcT : (w.1, -(1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hw.1, by norm_num⟩
  rcases hzt with hzt | hzt <;> rcases hwt with hwt | hwt
  · have hz' : z = (z.1, a / 2) := Prod.ext rfl hzt
    have hw' : w = (w.1, a / 2) := Prod.ext rfl hwt
    rw [hz', hw', P.eEI,
      P.eEI] at heq
    have aqI := P.injective eVD iZG heq
    have fO := congrArg Prod.fst aqI
    exact Prod.ext fO (hzt.trans hwt.symm)
  · have hz' : z = (z.1, a / 2) := Prod.ext rfl hzt
    have hw' : w = (w.1, p - a / 2) := Prod.ext rfl hwt
    rw [hz', hw', P.eEI,
      P.eEJ o8] at heq
    have htime : (1 / 2 : ℝ) = -(1 / 2 : ℝ) :=
      congrArg Prod.snd (P.injective eVD gcT heq)
    norm_num at htime
  · have hz' : z = (z.1, p - a / 2) := Prod.ext rfl hzt
    have hw' : w = (w.1, a / 2) := Prod.ext rfl hwt
    rw [hz', hw', P.eEJ o8,
      P.eEI] at heq
    have htime : -(1 / 2 : ℝ) = (1 / 2 : ℝ) :=
      congrArg Prod.snd (P.injective gcS iZG heq)
    norm_num at htime
  · have hz' : z = (z.1, p - a / 2) := Prod.ext rfl hzt
    have hw' : w = (w.1, p - a / 2) := Prod.ext rfl hwt
    rw [hz', hw', P.eEJ o8,
      P.eEJ o8] at heq
    have aqI := P.injective gcS gcT heq
    have fO := congrArg Prod.fst aqI
    exact Prod.ext fO (hzt.trans hwt.symm)
theorem acGo (P : uY e R j)
    {a : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    InjOn (P.cju a) (aWM (a / 2) (p - a / 2)) := by
  have htime (z : E) (hz : z ∈ aWM (a / 2) (p - a / 2)) :
      z.2 ∈ Icc (a / 2) (p - a / 2) := by
    rcases hz with ayS | hcap
    · exact ayS.2
    · have ht : z.2 = a / 2 ∨ z.2 = p - a / 2 := hcap.2
      rcases ht with ht | ht <;> rw [ht] <;> exact ⟨by linarith, by linarith⟩
  intro z hz w hw heq
  by_cases hzQ : z.1 ∈ Q
  · have hwQ : w.1 ∈ Q := (P.ktV o8 hmark w hw).mp
      (heq ▸ (P.ktV o8 hmark z hz).mpr hzQ)
    rw [P.gdS o8 hmark z hzQ,
      P.gdS o8 hmark w hwQ] at heq
    exact ndn (by linarith : 0 < a / 2)
      ⟨hzQ, htime z hz⟩ ⟨hwQ, htime w hw⟩ heq
  · have hwQ : w.1 ∉ Q := by
      intro h
      apply hzQ
      exact (P.ktV o8 hmark z hz).mp
        (heq.symm ▸ (P.ktV o8 hmark w hw).mpr h)
    have bCD : z ∈ D ×ˢ ({a / 2, p - a / 2} : Set ℝ) :=
      hz.elim (fun h => (hzQ h.1).elim) id
    have acGx : w ∈ D ×ˢ ({a / 2, p - a / 2} : Set ℝ) :=
      hw.elim (fun h => (hwQ h.1).elim) id
    exact acGw P o8 bCD acGx heq
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem rEV (P : uY e R j)
    (s : ℝ) {t : ℝ} (ht : t ∈ I) :
    e5 e (fun z : E => P.map (z.1, t)) (D ×ˢ ({s} : Set ℝ)) := by
  obtain ⟨K, hK, hKS⟩ := fuF s
  let A : E →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ E t)
  have hA : fF A K.space :=
    ⟨K, hK, rfl, K.wY A⟩
  have hmap : MapsTo A K.space (D ×ˢ I) :=
    fun _ hz => ⟨(hKS.subset hz).1, ht⟩
  have h := P.polyhedral.afH K hK hA hmap
  change e5 e (fun z : E => P.map (z.1, t)) K.space at h
  exact hKS ▸ h
theorem nbI (P : uY e R j)
    (he : j3 e R) {a : ℝ} (o8 : a / 2 < p - a / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (hC : e5 e aFE
      (Q ×ˢ Icc (a / 2) (p - a / 2))) :
    e5 e (P.cju a)
      (aWM (a / 2) (p - a / 2)) := by
  let f := P.cju a
  have jG : e5 e f (D ×ˢ ({a / 2} : Set ℝ)) :=
    (P.rEV (a / 2) (t := 1 / 2) (by norm_num)).congr (by
      intro z hz
      have heq : z = (z.1, a / 2) := Prod.ext rfl hz.2
      change P.map (z.1, (1 / 2 : ℝ)) = P.cju a z
      rw [heq, P.eEI])
  have j4 : e5 e f (D ×ˢ ({p - a / 2} : Set ℝ)) :=
    (P.rEV (p - a / 2) (t := -(1 / 2)) (by norm_num)).congr (by
      intro z hz
      have heq : z = (z.1, p - a / 2) := Prod.ext rfl hz.2
      change P.map (z.1, -(1 / 2 : ℝ)) = P.cju a z
      rw [heq, P.eEJ o8])
  have ahi : e5 e f (Q ×ˢ Icc (a / 2) (p - a / 2)) :=
    hC.congr (fun z hz => (P.gdS o8 hmark z hz.1).symm)
  have hS : aWM (a / 2) (p - a / 2) =
      (Q ×ˢ Icc (a / 2) (p - a / 2)) ∪
        ((D ×ˢ ({a / 2} : Set ℝ)) ∪ (D ×ˢ ({p - a / 2} : Set ℝ))) := by
    ext z
    simp only [aWM, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have rEW : IsClosed (D ×ˢ ({a / 2} : Set ℝ)) :=
    isClosed_closedBall.prod isClosed_singleton
  have rEX : IsClosed (D ×ˢ ({p - a / 2} : Set ℝ)) :=
    isClosed_closedBall.prod isClosed_singleton
  have hc : ContinuousOn f (aWM (a / 2) (p - a / 2)) := by
    rw [hS]
    exact ahi.continuousOn.union_of_isClosed
      (jG.continuousOn.union_of_isClosed j4.continuousOn rEW rEX)
      (isClosed_sphere.prod isClosed_Icc) (rEW.union rEX)
  obtain ⟨K, hK, hKS⟩ := fuG o8
  obtain ⟨J0, hJ0, dvi⟩ := dvh o8
  obtain ⟨J1, hJ1, ejo⟩ := fuF (a / 2)
  obtain ⟨J2, hJ2, ejp⟩ := fuF (p - a / 2)
  let J : Option Bool → SimplicialComplex ℝ E
    | none => J0
    | some false => J1
    | some true => J2
  have hJ (i : Option Bool) : (J i).faces.Finite := by
    rcases i with _ | b
    · exact hJ0
    · cases b
      · exact hJ1
      · exact hJ2
  have hPL (i : Option Bool) : e5 e f (J i).space := by
    rcases i with _ | b
    · exact dvi.symm ▸ ahi
    · cases b
      · exact ejo.symm ▸ jG
      · exact ejp.symm ▸ j4
  have hcover : K.space ⊆ ⋃ i, (J i).space := by
    intro z hz
    rcases hS.subset (hKS.subset hz) with ayS | hlo | hup
    · exact mem_iUnion.mpr ⟨none, dvi.symm.subset ayS⟩
    · exact mem_iUnion.mpr ⟨some false, ejo.symm.subset hlo⟩
    · exact mem_iUnion.mpr ⟨some true, ejp.symm.subset hup⟩
  have h := dJD he.cover he.compatible K hK J hJ
    (hKS.symm ▸ hc) hPL hcover
  exact hKS ▸ h
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X (Fin 3 → ℝ)}
  {R : Set X} {j : (Fin 2 → ℝ) → X}
omit [T2Space X] in
theorem mDl (P : uY e R j) : P.wR ⊆ R := by
  rintro _ ⟨z, hz, rfl⟩
  exact P.inside ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.acau {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {D S : Set X0} (b : adW e D S) (theta : ℝ)
    (zW : ∀ x ∈ S, (Q0 (q5 phi x)).2 = (theta : C0)) :
    ∃ G : C(unitInterval × X0, X0),
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior D →
        G (t, x) = q5 phi x) ∧
      (∀ x ∈ D, G (1, x) = cp6 theta
        (q5 phi x)) ∧
      e5 d (fun z => G (1, b.map z)) (closedBall (0 : V3) 1) ∧
      (∀ c : C0, c ≠ (theta : C0) →
        (fun x => (Q0 (G (1, x))).2) ⁻¹' {c} =
          (rG phi ⁻¹' {c}) \ interior D) ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨hPL, l, H, hl, hlS, oA⟩ :=
    jw.acav hd b theta zW
  let outer : C(unitInterval × X0, X0) :=
    (q5 phi).comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨G, aWl, anQ⟩ := ContinuousMap.e4J
    b.isCompact.isClosed H.toHomotopy.toContinuousMap outer (by
      intro t x hx
      rw [b.frontier_eq] at hx
      exact H.eq_fst t hx)
  have hzero (x : X0) : G (0, x) = q5 phi x := by
    by_cases hx : x ∈ D
    · exact (aWl 0 ⟨x, hx⟩).trans (H.apply_zero ⟨x, hx⟩)
    · exact anQ 0 x (fun hi => hx (interior_subset hi))
  have hone (x : X0) (hx : x ∈ D) :
      G (1, x) = cp6 theta (q5 phi x) :=
    (aWl 1 ⟨x, hx⟩).trans (H.apply_one ⟨x, hx⟩)
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have abw : aa8 e d
      (acD (Fin 0) (Fin 3) L0 (bda g)) := by
    rw [dKb]
    apply rqU hd jw theta g
    intro x
    by_cases hx : x ∈ D
    · exact Or.inr (hone x hx)
    · exact Or.inl (anQ 1 x (fun hi => hx (interior_subset hi)))
  refine ⟨G, hzero, anQ, hone, ?_, ?_,
    abw, ⟨cdv phi G hzero⟩,
    ⟨F.trans (cdv phi G hzero)⟩⟩
  · apply hPL.congr
    intro z hz
    exact (hone (b.map z) (b.image_closedBall.subset ⟨z, hz, rfl⟩)).symm
  · intro c hc
    ext x
    by_cases hx : x ∈ interior D
    · have hnormal : (Q0 (G (1, x))).2 = (theta : C0) := by
        rw [hone x (interior_subset hx), gdb]
      simp only [mem_preimage, mem_singleton_iff, hnormal, hc.symm, mem_sdiff, hx, not_true_eq_false,
        and_false]
    · change (Q0 (G (1, x))).2 = c ↔ rG phi x = c ∧ x ∉ interior D
      rw [anQ 1 x hx]
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
end PoincareMT.aY
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
  [FiniteDimensional ℝ F]
theorem acEv
    {gap : Set (E × F)} {arc : Set E} (e : gap ≃ₜ arc) (he : e.symm.f8)
    (r8 : ∀ x : gap, (e x : E) = (x : E × F).1) :
    ∃ f : E → F, fF f arc ∧
      aBN f '' arc = gap ∧
      ∀ x : arc, aBN f x = (e.symm x : E × F) := by
  obtain ⟨v, hv, hval⟩ := he
  let f : E → F := Prod.snd ∘ v
  have hf := hv.postcomp (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have r7 (x : arc) : aBN f x = (e.symm x : E × F) := by
    apply Prod.ext
    · exact ((r8 (e.symm x)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply x))).symm
    · change (v x).2 = (e.symm x : E × F).2
      exact congrArg Prod.snd (hval x).symm
  refine ⟨f, hf, ?_, r7⟩
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [r7 ⟨x, hx⟩]
    exact (e.symm ⟨x, hx⟩).property
  · intro y hy
    refine ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).property, ?_⟩
    exact (r7 (e ⟨y, hy⟩)).trans
      (congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩))
theorem acEw
    {s b : Set (E × F)} (hs : c8 (ℝ × ℝ) s b)
    {d q : Set E} {marks : Fin 4 → E}
    (C : cjz d q marks) (hm : Function.Injective marks)
    (gap : Fin 4 → Set (E × F)) (o8 : ∀ i, gap i ⊆ b)
    (hdis : Pairwise (fun i j ↦ Disjoint (gap i) (gap j)))
    (σ : Fin 4 ≃ Fin 4)
    (e : ∀ i, gap i ≃ₜ C.rim (σ i))
    (he : ∀ i, (e i).symm.f8)
    (r8 : ∀ i (x : gap i), (e i x : E) = (x : E × F).1) :
    ∃ (g : Fin 4 → E → F) (k : Fin 4 → (E × F) → ℝ),
      (∀ i, fF (g i) (C.ab0 i)) ∧
      (∀ i, aBN (g i) '' C.rim i = gap (σ.symm i)) ∧
      (∀ i, fF (k i) (aBN (g i) '' C.ab0 i)) ∧
      (∀ i x, x ∈ C.ab0 i → k i (aBN (g i) x) ∈ Icc 0 1 ∧
        (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i)) ∧
      c8 (ℝ × ℝ) (cFl g k s C.ab0)
        (fyY g k b (fun i ↦ C.rim i ∪ (C.aHE i ∪ C.aHE (i + 1)))
          C.rim (fun i ↦ marks (C.order i)) (fun i ↦ marks (C.order (i + 1)))) ∧
      fF (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1)
        (cFl g k s C.ab0) ∧
      (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) ''
        cFl g k s C.ab0 = Prod.fst '' s ∪ d := by
  choose f hf hfi hfv using fun i ↦
    acEv (e i) (he i) (r8 i)
  let f' : Fin 4 → E → F := fun i ↦ f (σ.symm i)
  have hf' (i : Fin 4) : fF (f' i) (C.rim i) := by
    simpa only [Equiv.apply_symm_apply] using hf (σ.symm i)
  have hfi' (i : Fin 4) : aBN (f' i) '' C.rim i = gap (σ.symm i) := by
    simpa only [Equiv.apply_symm_apply] using hfi (σ.symm i)
  have hbound (i : Fin 4) : aBN (f' i) '' C.rim i ⊆ b := by
    rw [hfi']; exact o8 _
  have aKY : Pairwise (fun i j ↦ Disjoint (aBN (f' i) '' C.rim i)
      (aBN (f' j) '' C.rim j)) := by
    intro i j hij
    rw [hfi', hfi']
    exact hdis (fun h ↦ hij (σ.symm.injective h))
  have j6 (i : Fin 4) : marks (C.order i) ≠ marks (C.order (i + 1)) := by
    intro h
    have hi := C.order.injective (hm h)
    fin_cases i <;> contradiction
  obtain ⟨g, k, hg, hk, hz, aj9, hmap, himage, _⟩ :=
    acEx hs C.ab0_ball C.d0P
      (fun _ ↦ subset_union_left) j6 f' hf' hbound aKY
  refine ⟨g, k, fun i ↦ (hg i).1, ?_, hk, hz, aj9, hmap, ?_⟩
  · intro i
    have hgg : aBN (g i) '' C.rim i = aBN (f' i) '' C.rim i :=
      Set.image_congr (fun x hx ↦ Prod.ext rfl ((hg i).2 hx))
    exact hgg.trans (hfi' i)
  · rw [himage]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact C.rDA i hxi
    · intro hx
      rcases C.ab0_cover.symm.subset hx with (hx | hx) | (hx | hx)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact mem_iUnion.mpr ⟨1, hx⟩
      · exact mem_iUnion.mpr ⟨2, hx⟩
      · exact mem_iUnion.mpr ⟨3, hx⟩
section nhW
variable [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  (hP : P ≤ K.lJ.pZ)
  [Fintype (ayD K P D)]
  (labels : ayD K P D ≃ Fin 2)
structure aLA where
  bands : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val)
  bjW : aDK K P D → E → ℝ
  rD3 : ∀ i, fF (bjW i) ((bands i.1).piece i.2)
  i3k : ∀ i x, x ∈ (bands i.1).piece i.2 → bjW i x ∈ Icc 0 1 ∧
    (bjW i x = 0 ↔ x ∈ (bands i.1).aJb i.2)
  acEy : c8 (ℝ × ℝ)
    (bNO K P D hD k9 bands bjW)
    (c6c K P D hD k9 bands bjW)
  gaps : geI K P D hD k9 bands bjW labels
  ape : cjz
    (K.aaB.aH1 (aT4 K P hP))
    (K.aaB.bez (aT4 K P hP))
    (bRt K P D k9 bands labels)
  matching : Fin 4 ≃ Fin 4
  bzx : Fin 4 → E → (aDK K P D → ℝ)
  cjB : Fin 4 → (E × (aDK K P D → ℝ)) → ℝ
  nhX : ∀ i, fF (bzx i) (ape.ab0 i)
  e5B : ∀ i,
    aBN (bzx i) '' ape.rim i = gaps.gap (matching.symm i)
  rD4 : ∀ i, fF (cjB i)
    (aBN (bzx i) '' ape.ab0 i)
  e5C : ∀ i x, x ∈ ape.ab0 i →
    cjB i (aBN (bzx i) x) ∈ Icc 0 1 ∧
      (cjB i (aBN (bzx i) x) = 0 ↔ x ∈ ape.rim i)
  disk : c8 (ℝ × ℝ)
    (cFl bzx cjB
      (bNO K P D hD k9 bands bjW) ape.ab0)
    (fyY bzx cjB
      (c6c K P D hD k9 bands bjW)
      (fun i ↦ ape.rim i ∪ (ape.aHE i ∪ ape.aHE (i + 1)))
      ape.rim (fun i ↦ bRt K P D k9 bands labels (ape.order i))
      (fun i ↦ bRt K P D k9 bands labels (ape.order (i + 1))))
  nhY : fF
    (fun p : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ) ↦ p.1.1)
    (cFl bzx cjB
      (bNO K P D hD k9 bands bjW) ape.ab0)
  af8_image :
    (fun p : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ) ↦ p.1.1) ''
      cFl bzx cjB
        (bNO K P D hD k9 bands bjW) ape.ab0 = K.space
noncomputable def aLA.carrier
    (C : aLA K P D hD k9 hP labels) :
    Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)) :=
  cFl C.bzx C.cjB
    (bNO K P D hD k9 C.bands C.bjW) C.ape.ab0
noncomputable def aLA.rim
    (C : aLA K P D hD k9 hP labels) :
    Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)) :=
  fyY C.bzx C.cjB
    (c6c K P D hD k9 C.bands C.bjW)
    (fun i ↦ C.ape.rim i ∪ (C.ape.aHE i ∪ C.ape.aHE (i + 1)))
    C.ape.rim
    (fun i ↦ bRt K P D k9 C.bands labels (C.ape.order i))
    (fun i ↦ bRt K P D k9 C.bands labels (C.ape.order (i + 1)))
def aLA.af8
    (_C : aLA K P D hD k9 hP labels) :
    ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)) → E := fun p ↦ p.1.1
theorem acDl
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (duN : P.IsTree) (dhB : D.IsTree) :
    Nonempty (aLA K P D hD k9 hP labels) := by
  obtain ⟨B, h, hh, hz, aj9, _, ⟨C⟩⟩ :=
    acEz K P D hD k9 labels hpure abz dhB
  obtain ⟨T⟩ := acCO K P D k9 B labels
    hpure abz hP duN
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, ht⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  obtain ⟨σ, hσ⟩ := acCh K P D hD k9 B h labels C
    hP hbound (fun i x hx ↦ (hz i x hx).2) _
    (i3m K P D k9 B labels)
    (nhe K P D k9 B labels) T
  choose e he hei heval using hσ
  obtain ⟨g, k, hg, o8, hk, hkz, oL, hmap, himage⟩ :=
    acEw aj9 T
      (i3m K P D k9 B labels)
      C.gap C.geJ C.ngU σ e hei heval
  refine ⟨{
    bands := B, bjW := h, rD3 := hh, i3k := hz
    acEy := aj9, gaps := C, ape := T, matching := σ
    bzx := g, cjB := k, nhX := hg, e5B := o8
    rD4 := hk, e5C := hkz, disk := oL
    nhY := hmap, af8_image := ?_ }⟩
  rw [himage, ktn K P D hD k9 hP hbound B h]
  rw [union_comm, ← K.aaB.gUa]
  simp only [union_compl_self, K.aaB.mRx]
  exact K.azA.aaN
end nhW
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  [Fintype (ayD K P D)]
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (h : aDK K P D → E → ℝ)
  (hP : P ≤ K.lJ.pZ)
  (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
private theorem rEi
    (s : ayD K P D) {x : E}
    (hx : x ∈ cNa K (aGU K P k9 s.val))
    (hxP : x ∈ K.aaB.aH1 (aT4 K P hP)) :
    x ∈ cdC K (aGU K P k9 s.val) ((B s).ends 0) ∪
      cdC K (aGU K P k9 s.val) ((B s).ends 1) := by
  have he := (br2 K.lJ.toPreAbstractSimplicialComplex P
    (dKu K k9) s.val).property
  have hc := (acDi K P hP _ he).subset ⟨hx,hxP⟩
  obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp hc
  change v ∈ (aGU K P k9 s.val).val at hv
  rw [(B s).bEn] at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl hxv
  · exact Or.inr ((Finset.mem_singleton.mp hv) ▸ hxv)
include hbound
theorem rEj
    (i : aDK K P D) {x : E}
    (hx : x ∈ (B i.1).aJb i.2)
    (hxP : x ∈ K.aaB.aH1 (aT4 K P hP)) :
    x ∈ ({(B i.1).gZK i.2,(B i.1).gZL i.2} : Set E) := by
  have aYU := (B i.1).d0O i.2 ((B i.1).gZB i.2 hx)
  have axW := rEi K P D k9 B hP i.1 aYU hxP
  have aij (j : Fin 2)
      (hj : x ∈ cdC K (aGU K P k9 i.1.val)
        ((B i.1).ends j)) :
      x = dio K (aGU K P k9 i.1.val)
        ((B i.1).ends j) ((B i.1).coface i.2).val := by
    apply (i3g K hbound _ ((B i.1).ends j) ?_
      ((B i.1).coface i.2).property.1 ((B i.1).coface i.2).property.2
      ((B i.1).cdA i.2)).subset
    · exact ⟨hj,hx⟩
    · fin_cases j <;> simp [(B i.1).bEn]
  rcases axW with ha | hb
  · exact Or.inl (aij 0 ha)
  · exact Or.inr (aij 1 hb)
private theorem acE9 {x : E}
    (hxD : x ∈ K.aaB.aH1
      (b3T K P D hD k9))
    (hxP : x ∈ K.aaB.aH1 (aT4 K P hP)) :
    x ∈ K.aaB.bez (b3T K P D hD k9) := by
  refine ⟨hxD,?_⟩
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hxP
  refine mem_iUnion₂.mpr ⟨p,?_,hxp⟩
  intro hpD
  have hcomp := (nhA K P D hD k9).symm.subset
    (Or.inl hpD)
  rw [nhB K P hP hbound k9] at hcomp
  exact hcomp hp
theorem acFa
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) :
    bNO K P D hD k9 B h ∩
        Prod.fst ⁻¹' K.aaB.bez (aT4 K P hP) ⊆
      c6c K P D hD k9 B h := by
  rintro z ⟨hzC,hzP⟩
  change z ∈ cXf h _ _ Finset.univ at hzC
  rcases hzC with ⟨x,hx,rfl⟩ | hzC
  · have hxP := hzP.1
    have hxr := acE9 K P D hD k9 hP hbound hx hxP
    apply (acCL h Finset.univ hxr).mpr
    intro i _ hxi
    exact rEj K P D k9 B hP hbound i hxi hxP
  · obtain ⟨i,_,x,hx,rfl⟩ := mem_iUnion₂.mp hzC
    have hxP := hzP.1
    have aYU := (B i.1).d0O i.2 hx
    have axW := rEi K P D k9 B hP i.1 aYU hxP
    have ktP : x ∈ cdD K (aGU K P k9 i.1.val) := by
      rcases axW with ha | hb
      · exact fyU K _ _ (by simp [(B i.1).bEn]) ha
      · exact fyU K _ _ (by simp [(B i.1).bEn]) hb
    have aLw : x ∈ (B i.1).rim i.2 := Or.inl ((B i.1).nh3 i.2 |>.subset ⟨hx,ktP⟩)
    apply (nhd h (fun j => ((B j.1).disk j.2).1) hz
      (ng3 K P D k9 B) Finset.univ
      (Finset.mem_univ i) aLw).mpr
    intro hxi
    exact rEj K P D k9 B hP hbound i hxi hxP
variable (labels : ayD K P D ≃ Fin 2)
  (C : geI K P D hD k9 B h labels)
theorem acFb
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) (i : Fin 4) :
    Prod.fst '' C.gap i ⊆
      K.aaB.bez (aT4 K P hP) := by
  rintro x ⟨z,hzg,rfl⟩
  by_cases he : z ∈ ({C.cXd i,C.cXe (i+1)} : Set _)
  · have hm := rC4 K P D hD k9 B h labels C i he
    rw [← nhe K P D k9 B labels] at hm
    obtain ⟨j,hj⟩ := hm
    exact hj ▸ rDi K P D k9 B labels hP j
  · have hzint : z ∈ gZD K P D hD k9 B h labels C i := ⟨hzg,he⟩
    apply rEh K P D hD k9 B h
      hP hbound hz
    exact ⟨z,⟨C.geJ i hzg,fun hc => Set.disjoint_left.mp
      (ngS K P D hD k9 B h labels C i) hzint hc⟩,rfl⟩
private theorem acFc
    (k : Fin 4) {z : E × (aDK K P D → ℝ)}
    (hzB : z ∈ e5E K P D k9 B h (bnN K P D labels k))
    (hzP : z.1 ∈ K.aaB.bez (aT4 K P hP)) :
    z ∈ ({d0S K P D k9 B h (bnN K P D labels k) 0,
      d0S K P D k9 B h (bnN K P D labels k) 1} : Set _) := by
  obtain ⟨x,hx,rfl⟩ := hzB
  have hm := (ng4 K P D k9 B hP
    (bnN K P D labels k).1).subset ⟨hx,hzP⟩
  rcases hm with he | he
  · exact Or.inl (congrArg (a1b h (bnN K P D labels k)) he)
  · exact Or.inr (congrArg (a1b h (bnN K P D labels k)) he)
theorem acFd
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) :
    bNO K P D hD k9 B h ∩
        Prod.fst ⁻¹' K.aaB.bez (aT4 K P hP) =
      ⋃ i : Fin 4, C.gap i := by
  apply Subset.antisymm
  · intro z rEk
    have hzr := acFa K P D hD k9 B h
      hP hbound hz rEk
    rcases C.nh4.symm.subset hzr with ⟨k,hzk⟩ | ⟨i,hzi⟩
    · have rP := acFc K P D k9 B h
        hP hbound labels k hzk rEk.2
      have hp := C.ktw (C.cqd.symm k)
      rw [C.cqd.apply_symm_apply k] at hp
      have eOc := hp.symm.subset rP
      rcases eOc with he | he
      · let j := C.cqd.symm k
        have hg := C.fyS (j-1)
        rw [sub_add_cancel] at hg
        exact mem_iUnion.mpr ⟨j-1,hg.1 (Or.inr he)⟩
      · exact mem_iUnion.mpr ⟨C.cqd.symm k,
          (C.fyS _).1 (Or.inl he)⟩
    · exact mem_iUnion.mpr ⟨i,hzi⟩
  · intro z eN6
    obtain ⟨i,hzi⟩ := mem_iUnion.mp eN6
    exact ⟨i3d K P D hD k9 B h (C.geJ i hzi),
      acFb K P D hD k9 B h hP hbound labels C hz i
        ⟨z,hzi,rfl⟩⟩
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry wZ Topology
namespace PoincareMT.aY.dO
open _root_.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem mJc
    (gamma : C(Q2, Ann)) (hinj : Function.Injective gamma)
    (f : V2 → P2) (hf : fF f Q2)
    (hvalue : ∀ x : Q2, f x = (gamma x : P2))
    (ahb : ∀ x : Q2, -1 < depth 8 (gamma x : P2) ∧ depth 8 (gamma x : P2) < 1)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1) :
    ∃ H : Ann ≃ₜ Ann, H.f8 ∧ H.symm.f8 ∧
      (∀ (b : Bool) (z : Circle), H (ab3 b z) = ab3 b z) ∧
      H '' range gamma = range aU1 ∧
      ∃ q : Q2 ≃ₜ Circle, ∀ x : Q2, H (gamma x) = aU1 (q x) := by
  classical
  let ambient : C(Q2, P2) := ⟨fun x => gamma x, continuous_subtype_val.comp gamma.continuous⟩
  have bpR : Function.Injective ambient := fun x y h => hinj (Subtype.ext h)
  obtain ⟨n, P, hP, hi, hPb⟩ :=
    ruI ambient bpR f hf hvalue
  have fq : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1 := by
    intro x hx
    obtain ⟨z, rfl⟩ := hPb.subset hx
    exact ahb z
  have kN : ∀ x, (gamma x : P2) ∈ P.boundary ℝ := fun x =>
    hPb.symm.subset (mem_range_self x)
  obtain ⟨aZe, _⟩ := kit
    P hP hi fq gamma kN anv
  obtain ⟨outer, inner, o9, hinner, hoo, hoi, hio, hii, hcover, hinter⟩ :=
    Annuli.iSG P hP hi
      (L := 8) (d := 1) (by norm_num) (by norm_num) fq aZe
  have hout : aeD 8 (-1) \ P.inside ⊆ Ann :=
    subset_union_left.trans hcover.subset
  have hin : closure P.inside \ interior (aeD 8 1) ⊆ Ann :=
    subset_union_right.trans hcover.subset
  have hC₀ : P.boundary ℝ ⊆ aeD 8 (-1) \ P.inside :=
    hinter.symm.subset.trans inter_subset_left
  have hC₁ : P.boundary ℝ ⊆ closure P.inside \ interior (aeD 8 1) :=
    hinter.symm.subset.trans inter_subset_right
  have hB₀ : range (fun z => (ab3 false z : P2)) ⊆
      aeD 8 (-1) \ P.inside := by
    rintro _ ⟨z, rfl⟩
    have hd := bcZ false z
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    refine ⟨(a0d _ _ _).mpr hd.ge, ?_⟩
    intro hz
    have hs := (Annuli.dX3 P hP hi fq).2.1
      (subset_closure hz)
    have hh := (bgn _ _ _).mp hs
    linarith
  have hB₁ : range (fun z => (ab3 true z : P2)) ⊆
      closure P.inside \ interior (aeD 8 1) := by
    rintro _ ⟨z, rfl⟩
    have hd := bcZ true z
    simp only [↓reduceIte] at hd
    refine ⟨subset_closure (aZe ((a0d _ _ _).mpr hd.ge)), ?_⟩
    intro hz
    have hh := (bgn _ _ _).mp hz
    linarith
  obtain ⟨O, J, parameter, hO, hJ, eyU, d5E, bCu, ncO⟩ :=
    aceU outer inner o9 hinner hout hin hC₀ hC₁
      hB₀ hB₁ hoo hoi hio hii
  obtain ⟨G, hG, duu, cUC⟩ := acfb
    O J parameter hO hJ hcover hinter eyU d5E bCu ncO
  let toPolygon : Q2 → P.boundary ℝ := fun x => ⟨gamma x, kN x⟩
  have acfc : Continuous toPolygon := ambient.continuous.subtype_mk _
  have acfd : Function.Injective toPolygon := by
    intro x y h
    exact hinj (Subtype.ext (congrArg (fun z : P.boundary ℝ => (z : P2)) h))
  have acfe : Function.Surjective toPolygon := by
    intro y
    obtain ⟨x, hx⟩ := hPb.subset y.property
    exact ⟨x, Subtype.ext hx⟩
  let Q : Q2 ≃ₜ P.boundary ℝ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toPolygon ⟨acfd, acfe⟩) acfc
  let q : Q2 ≃ₜ Circle := Q.trans parameter.symm
  have aQu (x : Q2) : G.symm (gamma x) = aU1 (q x) := by
    apply G.injective
    rw [G.apply_symm_apply]
    apply Subtype.ext
    rw [cUC]
    change (gamma x : P2) = (parameter (parameter.symm (Q x)) : P2)
    rw [parameter.apply_symm_apply]
    rfl
  refine ⟨G.symm, hG.symm, hG, ?_, ?_, q, aQu⟩
  · intro b z
    apply G.injective
    rw [G.apply_symm_apply, duu]
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, (aQu x).symm⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := q.surjective z
      exact ⟨gamma x, mem_range_self x, aQu x⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem aceB (x : Ann) (r : P2) (c : ℝ)
    (hr : r.2 ∈ Icc (-1 : ℝ) 1)
    (r8 : aen 8 (by norm_num) ((r.1 : Circle), r.2) = x) :
    x ∈ range (fun t : I => axd (t, (c : Circle))) ↔
      ∃ k : ℤ, r.1 = c + 32 * (k : ℝ) := by
  constructor
  · rintro ⟨t, ht⟩
    have heq := r8.trans (congrArg Subtype.val ht).symm
    dsimp only at heq
    rw [cWT] at heq
    have hp := congrArg Prod.fst (cVJ (L := 8) (d := 1)
      (by norm_num) (by norm_num)
      (a₁ := ((r.1 : Circle), ⟨r.2, hr⟩))
      (a₂ := ((c : Circle), ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩)) heq)
    change (r.1 : Circle) = (c : Circle) at hp
    have hz : ((r.1 - c : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub, hp, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mp hz
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul] at hk
    linarith
  · rintro ⟨k, hk⟩
    let t : I := ⟨(r.2 + 1) / 2, by constructor <;> linarith [hr.1, hr.2]⟩
    refine ⟨t, Subtype.ext ?_⟩
    dsimp only
    rw [cWT, ← r8]
    have hp : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]; ring⟩
    rw [hk, AddCircle.coe_add, hp, add_zero]
    change aen 8 (by norm_num) ((c : Circle), 2 * (t : ℝ) - 1) =
      aen 8 (by norm_num) ((c : Circle), r.2)
    congr 2
    change 2 * ((r.2 + 1) / 2) - 1 = r.2
    ring
theorem aceC
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma)
    (r : ℝ → P2) (hr : fF r (Icc 0 1))
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (r8 : ∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 32)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x))
    (kS : ∃ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)) :
    ∃ (G : Ann ≃ₜ Ann) (r' : ℝ → P2), bHk G ∧
      fF r' (Icc 0 1) ∧ InjOn r' (Icc 0 1) ∧
      r' 0 = (0, -1) ∧ r' 1 = (0, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (r' t).2 ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (r' t).2 ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ t : I, aen 8 (by norm_num) (((r' t).1 : Circle), (r' t).2) = G (gamma t)) ∧
      (∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        ∀ k : ℤ, r' s = r' t + (32 * (k : ℝ), 0) → s = t ∧ k = 0) ∧
      {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r' x).1 = c + 32 * (k : ℝ)}.Finite ∧
      {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r' x).1 = c + 32 * (k : ℝ)}.ncard + 2 =
        {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.ncard ∧
      ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r' x).1 = c + 32 * (k : ℝ) →
        ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
          ∀ y ∈ Icc a b, (r' y).1 - (c + 32 * (k : ℝ)) = m * (y - x) := by
  obtain ⟨n, lo, hi, D, E, H, J, F, Fi, Q, Qi, _, hlo, hhi, _, oT,
    hD, hE, aa9, hH0, hJ0, hHc, ncD, hJc, gdM, auH, bXY,
    hFv, b3O, hQv, ncE, hPL, hfin, hcount, l7⟩ :=
    aceD hr
      (rvo gamma hinj r8) ju kZ
      (congrArg Prod.snd hr0) (congrArg Prod.snd hr1)
      (congrArg Prod.fst hr0) (congrArg Prod.fst hr1)
      (rvp gamma hinj r8) hc hfinite hreg kS
  have kqY {S : Set P2} (hS : c8 P2 S (frontier S)) :
      fF F (Icc (0 : ℝ) 1 ×ˢ S) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ S) ∧
      fF Q (Icc (0 : ℝ) 1 ×ˢ S) ∧
      fF Qi (Icc (0 : ℝ) 1 ×ˢ S) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hS
    rw [← hKs]
    exact hPL K hK
  obtain ⟨G, hG, ko, axW⟩ := aceE (c + 32 * (n : ℝ))
    hD hE oT hlo.le hhi.le aa9 H J hH0 hJ0 auH bXY hHc ncD hJc gdM
    F Fi Q Qi (kqY hD).1 (kqY hD).2.1
    (kqY hE).2.2.1 (kqY hE).2.2.2
    (fun t z => hFv t z) (fun t z => b3O t z)
    (fun t z => hQv t z) (fun t z => ncE t z)
  obtain ⟨hg0, hg1⟩ := aceF gamma r8 hr0 hr1
  have aceG (t : I) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
      depth 8 (gamma t : P2) ∈ Ioo (-1 : ℝ) 1 := by
    rw [← r8, bpu (by norm_num)
      (by have hh := abs_le.mpr (ju t t.property); linarith)]
    exact kZ t ht
  obtain ⟨r', hr', hi', hr'0, hr'1, _, c3Y, a3J, dlr, k69⟩ :=
    aceI gamma hinj
      (fun t => aen 8 (by norm_num) (((r t).1 : Circle), (r t).2))
      (aceJ hr (fun t => ju t t.property)) r8
      hg0 hg1 aceG r hr hr0 hr1 (fun t => ju t t.property) r8 G hG
  have zW : ((c + 32 * (n : ℝ) : ℝ) : Circle) = (c : Circle) := by
    have hp : ((32 * (n : ℝ) : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨n, by simp [zsmul_eq_mul]; ring⟩
    rw [AddCircle.coe_add, hp, add_zero]
  have hequiv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (∃ k : ℤ, (r' x).1 = c + 32 * (k : ℝ)) ↔
      ∃ j : ℤ, (J 1 (H 1 (aEi r (c + 32 * (n : ℝ) + 32 * (j : ℝ)) x))).2 = 0 := by
    rw [← aceB (G (gamma ⟨x, hx⟩)) (r' x) c (c3Y x hx)
      (dlr ⟨x, hx⟩)]
    have hh := axW (gamma ⟨x, hx⟩) (r x) (ju x hx) (r8 ⟨x, hx⟩).symm
    rw [zW] at hh
    exact hh
  have aKF : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r' x).1 = c + 32 * (k : ℝ)} =
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ,
        (J 1 (H 1 (aEi r (c + 32 * (n : ℝ) + 32 * (j : ℝ)) x))).2 = 0} := by
    ext x
    exact and_congr_right (hequiv x)
  refine ⟨G, r', hG, hr', hi', hr'0, hr'1, c3Y, a3J, dlr, k69,
    aKF.symm ▸ hfin, ?_, ?_⟩
  · rw [aKF]
    exact hcount
  · intro x k hx hk
    obtain ⟨j, hj⟩ := (hequiv x hx).mp ⟨k, hk⟩
    obtain ⟨u, v, m, hu, hux, hxv, hv, hm, acP⟩ := l7 j x hx hj
    exact aceK hlo hhi
      (fun z hz => ⟨Ioo_subset_Icc_self (aa9 (Or.inl hz)).1, (aa9 (Or.inl hz)).2⟩)
      (fun z hz => ⟨Ioo_subset_Icc_self (aa9 (Or.inr hz)).1, (aa9 (Or.inr hz)).2⟩)
      (H 1) (J 1) (auH 1) (bXY 1) G ko gamma r r' hr.continuousOn hr'.continuousOn
      (fun t => ju t t.property) (fun t => c3Y t t.property) r8 dlr
      j hu hux hxv hv hm hj acP hk
end PoincareMT.aY.dO
end
section
open Set Geometry amA
namespace PoincareMT.aY
open acr
local notation "V3" => (Fin 3 → ℝ)
theorem rrj
    {X ι : Type*} [MetricSpace X] (e : ι → Qa X V3)
    {R N M O A B : Set X}
    (hNR : N ⊆ R) (hMR : M ⊆ R) (hcover : N ∪ M = R)
    (nZ : N ∩ M = A ∪ B) (hne : (A ∪ B).Nonempty)
    (hO : IsClosed O) (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (z4 : ∀ T ∈ ({N, M} : Set (Set X)), Qc T ∧ ∃ _he : j3 e T,
      frontier T = (T ∩ O) ∪ (A ∪ B) ∧
      ∀ P ∈ ({A, B} : Set (Set X)),
        (∃ hPT : P ⊆ T, ∀ x : P, Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hPT) x)) ∧
        ∀ x ∈ P ∩ O,
          ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : Qa X V3),
            psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
            x ∈ G.source ∧
            (∀ y ∈ G.source, y ∈ T ↔ 0 ≤ psi (G y)) ∧
            ∀ y ∈ G.source, y ∈ P ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    (∀ x : N, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hNR) x)) ∧
      ∀ x : M, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMR) x) := by
  have dTT (T : Set X) (hT : T ∈ ({N, M} : Set (Set X))) :
      Qc T ∧ ∃ hST : A ∪ B ⊆ T,
        (∀ x : ↥(A ∪ B),
          ∃ c : Qa (↥(A ∪ B) × Ico (0 : ℝ) 1) T,
            aeM x ∈ c.source ∧
              ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hST y) ∧
        ∀ x : ↥(A ∪ B), Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hST) x) := by
    obtain ⟨hTc, he, hf, hp⟩ := z4 T hT
    obtain ⟨hST, hlocal⟩ := m72 he (he.closed.inter hO)
      hA hB hf hdis (by
        intro P hP x hx
        obtain ⟨psi, lambda, w, v, G, hpw, hpv, hlv, hxG, hGN, hGP⟩ :=
          (hp P hP).2 x ⟨hx.1, hx.2.2⟩
        exact ⟨G, psi, lambda, w, v, hpw, hpv, hlv, hxG, hGN, hGP⟩)
    refine ⟨hTc, hST, hlocal, ?_⟩
    obtain ⟨hAT, m75⟩ := (hp A (Or.inl rfl)).1
    obtain ⟨hBT, m76⟩ := (hp B (Or.inr rfl)).1
    exact FundamentalGroup.ko4 hA hB hdis rfl
      hST (fun _ => m75) (fun _ => m76)
  obtain ⟨hN, hSN, hcN, hpN⟩ := dTT N (Or.inl rfl)
  obtain ⟨hM, hSM, hcM, hpM⟩ := dTT M (Or.inr rfl)
  have cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion inter_subset_left y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcN
  have cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion inter_subset_right y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcM
  have dvg : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpN
  have d0a : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpM
  exact m77 hN hM hNR hMR hcover
    (nZ.symm ▸ hne) cE8 cWQ dvg d0a
end PoincareMT.aY
end
section
namespace PoincareMT.aY
variable {M : Type*} [Qb M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
theorem aakB
    (P : dsW (M := M))
    (gck : bwH (Fin 3 → ℝ) ∅)
    (gcl : ∀ J : Finset (Fin 3), J.card = 1 →
      bwH (Fin 3 → ℝ) J)
    (gcm : ∀ J : Finset (Fin 3), J.card = 2 →
      bwH (Fin 3 → ℝ) J) :
    gQy P :=
  abTi P
    (abMd (by simp)
      gck gcl gcm)
end PoincareMT.aY
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY.a57
local notation "V" => (Fin 3 → ℝ)
private theorem abLQ :
    Icc lowerBound upperBound ⊆ closedBall (0 : V) 2 := by
  have hlo (i : Fin 3) : (-2 : ℝ) ≤ lowerBound i := by
    fin_cases i <;> norm_num [lowerBound]
  have hhi (i : Fin 3) : upperBound i ≤ (2 : ℝ) := by
    fin_cases i <;> norm_num [upperBound]
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(hlo i).trans (hx.1 i), (hx.2 i).trans (hhi i)⟩
private theorem abLR :
    Icc lowerBound upperBound ⊆ ap1 ({0, 1} : Finset (Fin 3)) := by
  intro x hx i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact abs_le.mpr ⟨hx.1 0, hx.2 0⟩
  · exact abs_le.mpr ⟨hx.1 1, hx.2 1⟩
private theorem abLS :
    coordinates '' bUX (-1) 1 = closedBall (0 : V) 1 := by
  ext x
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [Real.norm_eq_abs]
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    fin_cases i
    · exact abs_le.mpr hp.1.1
    · exact abs_le.mpr hp.1.2
    · exact abs_le.mpr hp.2
  · intro hx
    refine ⟨((x 0, x 1), x 2), ⟨⟨abs_le.mp (hx 0), abs_le.mp (hx 1)⟩,
      abs_le.mp (hx 2)⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
theorem abJd
    (T : ei9 frame)
    (e : ∀ j, source.disk j ≃ₜ T.disk j) (he : ∀ j, (e j).f8)
    (hfix : ∀ j (x : source.disk j), (x : V) ∈ frame.rim j → (e j x : V) = x) :
    ∃ Q : V ≃ₜ V,
      fF (Q : V → V) (closedBall (0 : V) 1) ∧
      (∀ x : V, 2 ≤ ‖x‖ → Q x = x) ∧
      EqOn Q id ((ap1 ({0, 1} : Finset (Fin 3)))ᶜ ∪
        frontier (ap1 ({0, 1} : Finset (Fin 3)))) ∧
      Q '' source.carrier = T.carrier ∧
      MapsTo Q (closedBall (0 : V) 1) T.carrier := by
  obtain ⟨Q, hQ, dss, a16⟩ :=
    abLT (by simp) frame source T e he hfix
  have abLU : closedBall (0 : V) 1 ⊆ Icc frame.lower frame.upper :=
    rkw.trans source.cMQ
  have m5I := (dIA (by norm_num : (-1 : ℝ) < 1)).affine_image
    coordinates.toContinuousAffineMap coordinates.injective.injOn
  change c8 ((ℝ × ℝ) × ℝ) (coordinates '' bUX (-1) 1)
    (coordinates '' ((rE (-1) 1 ∪ aA7 (-1)) ∪ aA7 1)) at m5I
  rw [abLS] at m5I
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := m5I
  refine ⟨Q, ?_, ?_, ?_, dss, ?_⟩
  · rw [← hKs]
    exact hQ.restrict K hK (hKs.subset.trans abLU)
  · intro x hx
    apply a16
    intro hxi
    have hball := interior_mono abLQ hxi
    rw [interior_closedBall (0 : V) (by norm_num : (2 : ℝ) ≠ 0)] at hball
    exact (not_lt_of_ge hx) (mem_ball_zero_iff.mp hball)
  · intro x hx
    apply a16
    intro hxi
    have hc := interior_mono abLR hxi
    rcases hx with hx | hx
    · exact hx (interior_subset hc)
    · exact hx.2 hc
  · intro x hx
    exact dss.subset (mem_image_of_mem Q (rkw hx))
end PoincareMT.aY.a57
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abMy
    {E V : Type*} [Qd E] [Qe ℝ E]
    [Qd V] [Qe ℝ V]
    {S : Set E} {D P : Set V}
    (u : S ≃ₜ P) (param : E → D)
    (u7 : ∀ x : S, (param x : V) = (u x : V))
    (p : V → V) (ba3 : EqOn p id P)
    (G : D ≃ₜ D) (A : V ≃ₜ V)
    (hA : ∀ y : D, A (p y) = p (G y))
    (hf : fF (fun x => p (G (param x))) S) :
    (u.trans (A.image P)).f8 := by
  refine ⟨fun x => p (G (param x)), hf, ?_⟩
  intro x
  have hpx : (param x : V) ∈ P := (u7 x).symm ▸ (u x).property
  have h := hA (param x)
  rw [ba3 hpx, u7 x] at h
  exact h
private theorem abMz :
    c8 ((ℝ × ℝ) × ℝ) (closedBall (0 : Fin 3 → ℝ) 1)
      (sphere (0 : Fin 3 → ℝ) 1) := by
  let c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨f, hf, hfb⟩ := a57.source.ball.aXz c
  apply a57.source.ball.bnm sphere_subset_closedBall
    f.symm hf.symm
  intro x
  have h := hfb (f.symm x)
  rw [f.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
  exact h.symm
theorem abMo
    {V : Type*} [Qd V] [Qe ℝ V]
    [FiniteDimensional ℝ V] {P B : Set V} (hBP : B ⊆ P)
    (u : closedBall (0 : Fin 3 → ℝ) 1 ≃ₜ P)
    (huB : ∀ x : closedBall (0 : Fin 3 → ℝ) 1,
      (u x : V) ∈ B ↔ (x : Fin 3 → ℝ) ∈ sphere (0 : Fin 3 → ℝ) 1)
    (A : V ≃ₜ V) (huA : (u.trans (A.image P)).f8) :
    c8 ((ℝ × ℝ) × ℝ) (A '' P) (A '' B) := by
  let f := u.trans (A.image P)
  apply abMz.bnm (image_mono hBP) f.symm huA.symm
  intro y
  have hy : A (u (f.symm y)) = (y : V) :=
    congrArg Subtype.val (f.apply_symm_apply y)
  have hmem : (y : V) ∈ A '' B ↔ (u (f.symm y) : V) ∈ B := by
    rw [← hy]
    exact A.injective.mem_set_image
  exact hmem.trans (huB (f.symm y))
theorem abMr
    {V : Type*} [Qd V] [Qe ℝ V]
    [FiniteDimensional ℝ V] {s t q : Set V}
    (hs : c8 (ℝ × ℝ) s q)
    (e : s ≃ₜ t) (he : e.f8)
    (hfix : ∀ x : s, (x : V) ∈ q → (e x : V) = x) :
    c8 (ℝ × ℝ) t q := by
  have hqt : q ⊆ t := by
    intro x hx
    have hxval := (e ⟨x, hs.1 hx⟩).property
    rwa [hfix ⟨x, hs.1 hx⟩ hx] at hxval
  have hmem := e.aH0 (Homeomorph.refl q) hs.1 hqt
    (fun x => Subtype.ext (hfix ⟨x, hs.1 x.property⟩ x.property))
  apply hs.bnm hqt e.symm he.symm
  intro y
  have h := hmem (e.symm y)
  rw [e.apply_symm_apply] at h
  exact h.symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "Y" => ((Set.singleton c4n)ᶜ : Set W)
local notation "V3" => (Fin 3 → ℝ)
theorem abIx
    (h : Qa ayp.Ambient V3) (hsource : h.source = univ)
    (wall : ∀ e : Y → Qa Y V3, b2X e)
    (brown : dhy) :
    ∃ (d : ((Fin 0 → ℝ) × V3) → Qa W V3)
      (charts : Set (Qa W V3)),
      aex (Fin 0) (Fin 3) afV d ∧
      j3 (fun c : charts => (c : Qa W V3))
        (p7 (Fin 0) (Fin 3) afV) ∧
      ∃ (r : ℝ) (c : charts), 0 < r ∧ r ≤ 1 / 64 ∧
        ∀ x : V3, ‖x‖ ≤ r →
          (0, QuotientAddGroup.mk x) ∈ (c : Qa W V3).source ∧
          (c : Qa W V3) (0, QuotientAddGroup.mk x) =
            h (ayp.vector x) := by
  classical
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space W := e4r.isEmbedding.t2Space
  have hY : IsOpen Y := isClosed_singleton.isOpen_compl
  obtain ⟨d, hd⟩ := abKK
    (Fin 0) (Fin 3) afV (by simp)
  have hR : p7 (Fin 0) (Fin 3) afV = univ := by
    ext x
    have hx : x.1 = 0 := Subsingleton.elim _ _
    simp [p7, hx]
  have m5s : j3 d (univ : Set W) := by
    simpa only [hR] using hd.domain
  obtain ⟨_, e, r, i, K, _, _, hK, hKD, ⟨s⟩, _, hball,
    hr, dsP, _, ana⟩ :=
    abKL h hsource wall brown ∅ isCompact_empty
  let : Nonempty Y := ⟨i⟩
  let j : Qa Y W :=
    hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → W)
  have hjs : j.source = univ := rfl
  have hj (y : Y) : y ∈ j.source := by rw [hjs]; exact mem_univ y
  let KX : Set W := (Subtype.val : Y → W) '' K
  let D : Set W := (interior KX)ᶜ
  have hKX : Qc KX := hK.image continuous_subtype_val
  have hD : IsClosed D := isOpen_interior.isClosed_compl
  have hjK : j.IsImage K KX := by
    intro y _
    exact Subtype.val_injective.mem_set_image
  have hreg : closure (interior KX) = KX := by
    apply Subset.antisymm (closure_minimal interior_subset hKX.isClosed)
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ closure (interior K) := hKD.aJn.symm ▸ hy
    exact closure_mono (hY.isOpenMap_subtype_val.image_interior_subset K)
      (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy', rfl⟩)
  have aHS : frontier KX = (Subtype.val : Y → W) '' frontier K := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hKX.isClosed.frontier_subset hx
      exact ⟨y, (hjK.frontier.apply_mem_iff (hj y)).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hjK.frontier.apply_mem_iff (hj y)).mpr hy
  have bhB : frontier D = (Subtype.val : Y → W) '' frontier K := by
    change frontier ((interior KX)ᶜ) = _
    rw [frontier_compl]
    simpa only [frontier, hreg, interior_interior, hKX.isClosed.closure_eq] using aHS
  have hlocal (y : Y) (_hy : y ∈ (univ : Set Y)) :
      (y : W) ∈ D ↔ y ∉ interior K := by
    exact not_congr (hjK.interior.apply_mem_iff (hj y))
  have hold : (univ : Set W) \ D ⊆ Y := by
    rintro x ⟨_, hx⟩
    have hxi : x ∈ interior KX := not_not.mp hx
    obtain ⟨y, _, rfl⟩ := interior_subset hxi
    exact y.property
  have mD (i : Y) (l : (Fin 0 → ℝ) × V3) :
      (j.symm.trans (e i)).symm.trans ((d l).restrOpen ∅ isOpen_empty) ∈
        jz V3 := by
    apply (amL _).mpr
    apply k7.locality
    intro x hx
    exact False.elim hx.2.2
  obtain ⟨charts, abp, bVI, _⟩ :=
    rjn hY e hKD s d m5s hD bhB
      (Subset.refl _) isOpen_univ (subset_univ _) hlocal hball
      isOpen_univ isOpen_empty (subset_univ _) (by simp)
      (by simp) hold (by simp) mD
  let c := (j.symm.trans (e i)).restrOpen Dᶜ hD.isOpen_compl
  have hc : c ∈ charts := bVI i
  refine ⟨d, charts, hd, hR.symm ▸ abp, r, ⟨c, hc⟩, hr, dsP, ?_⟩
  intro x hx
  obtain ⟨z, hz, hzK, hzi, aB0⟩ := ana x hx
  have bi6 : (z : W) ∉ D := by
    exact fun hn => hn (hY.isOpenMap_subtype_val.image_interior_subset K ⟨z, hzK, rfl⟩)
  have hzc : (z : W) ∈ c.source := by
    refine ⟨⟨j.map_source (hj z), ?_⟩, bi6⟩
    change j.symm (j z) ∈ (e i).source
    rw [j.left_inv (hj z)]
    exact hzi
  have hzcv : c (z : W) = h (ayp.vector x) := by
    change e i (j.symm (j z)) = _
    rw [j.left_inv (hj z)]
    exact aB0
  change (0, QuotientAddGroup.mk x) ∈ c.source ∧ c (0, QuotientAddGroup.mk x) = _
  rw [← hz]
  exact ⟨hzc, hzcv⟩
end PoincareMT.aY
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem z7Q
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (hcount : (F.event T hT).w6 = 0) {n : ℕ}
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qc (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (S : aAG D (aN6 F T hT P)) :
    Nonempty (fqC F T hT) := by
  classical
  by_cases hD : Nonempty (aN6 F T hT P).carrier
  · exact qJh F T hT P hD
      D bhY efH efI S
  · apply z7N F T hT hcount
    intro x hx
    exact (hD ⟨azT F T hT P ⟨x, hx⟩⟩).elim
end PoincareMT.M38
end
