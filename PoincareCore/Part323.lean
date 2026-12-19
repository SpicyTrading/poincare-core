/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part316
import PoincareCore.Part315
import PoincareCore.Part314
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem mu8
    {s : S2 → E3} (hs : Topology.IsEmbedding s)
    (m : Qb E2 S2) {V : Set E2} (hV : IsOpen V)
    (hVm : V ⊆ m.source) :
    ∃ U : Set E3, IsOpen U ∧ (s ∘ m) '' V ⊆ U ∧
      range s ∩ U ⊆ (s ∘ m) '' V := by
  obtain ⟨U, hU, heq⟩ := hs.isInducing.isOpen_iff.mp
    (m.isOpen_image_of_subset_source hV hVm)
  refine ⟨U, hU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change m x ∈ s ⁻¹' U
    rw [heq]
    exact mem_image_of_mem m hx
  · rintro _ ⟨⟨q, rfl⟩, hq⟩
    have hqm : q ∈ m '' V := by rw [← heq]; exact hq
    obtain ⟨x, hx, rfl⟩ := hqm
    exact mem_image_of_mem (s ∘ m) hx
theorem zNK
    {s t : S2 → E3} (hs : Topology.IsEmbedding s) (ht : Topology.IsEmbedding t)
    (m n : Qb E2 S2) {V : Set E2} (hV : IsOpen V)
    (hVm : V ⊆ m.source) (hVn : V ⊆ n.source)
    (heq : EqOn (s ∘ m) (t ∘ n) V) :
    ∃ U : Set E3, IsOpen U ∧ (s ∘ m) '' V ⊆ U ∧
      range s ∩ U = range t ∩ U := by
  obtain ⟨A, hA, hVA, frt⟩ := mu8 hs m hV hVm
  obtain ⟨B, hB, hVB, fru⟩ := mu8 ht n hV hVn
  have himage : (s ∘ m) '' V = (t ∘ n) '' V := image_congr heq
  refine ⟨A ∩ B, hA.inter hB, subset_inter hVA (himage ▸ hVB), ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hU⟩
    obtain ⟨x, hx, hxy⟩ := himage ▸ frt ⟨hy, hU.1⟩
    exact ⟨⟨n x, hxy⟩, hU⟩
  · rintro ⟨hy, hU⟩
    obtain ⟨x, hx, hxy⟩ := himage.symm ▸ fru ⟨hy, hU.2⟩
    exact ⟨⟨m x, hxy⟩, hU⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
def zNd (d : ahp.alJ M P p e) :
    alJ M P p e :=
  { d with aqJ := d.aqJ.elim Or.inl (fun h => Or.inr (Or.inl h)) }
def zM5 (d : ahp.ayn M P p e) :
    ayn M P p e :=
  { d with toalJ := zNd d.toalJ }
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev S1 := sphere (0 : E2) 1
def eeM {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (A : axt v g B C) : A.a67 → S1 → S2 :=
  Sum.elim A.bhT A.bt5
theorem zz1 {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (A : axt v g B C) (i : A.a67) :
    range (eeM A i) ⊆ aQL A i := by
  rcases i with j | j
  · rintro q ⟨x, rfl⟩
    exact Or.inl (A.j57 j x)
  · rintro q ⟨x, rfl⟩
    exact Or.inl (A.j58 j x)
theorem zz2
    {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
    (A : axt v g B C) :
    (⋃ i, range (eeM A i)) =
      {q | inner Real v (g q) = A.adT} ∪
      {q | inner Real v (g q) = A.adM} := by
  change (⋃ i : A.aE1 ⊕ A.aLu, range (eeM A i)) = _
  rw [iUnion_sum]
  exact congrArg₂ (fun S T : Set S2 => S ∪ T)
    A.ezM A.gNX
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
def eYv (d : alJ M P p e)
    (i : Fin 3) (q : S1) : E3 :=
  d.flatten (g (eeM d.ends (d.labels i) q))
theorem zz3 (d : alJ M P p e)
    (hg : g ∈ M.tree.leaves) (i : Fin 3) :
    Continuous (eYv d i) := by
  have hc : Continuous (eeM d.ends (d.labels i)) := by
    cases d.labels i with
    | inl j => exact (d.ends.eeN j).1.continuous
    | inr j => exact (d.ends.j59 j).1.continuous
  exact d.flatten.contMDiff.continuous.comp
    ((M.tree.bhS hg).contMDiff.continuous.comp hc)
theorem qqk (d : alJ M P p e) (z : Real) :
    (d.flatten ∘ g) '' {q | inner Real (M.v : E3) (g q) = z} =
      Saddle.slice (d.A z) z := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hh : d.flatten (g q) 2 = z := (eeO d _).trans hq
    change Saddle.toE3 (Saddle.toE2 (d.flatten (g q))) z ∈ d.flatten '' range g ∧ _
    refine ⟨?_, hh⟩
    rw [← hh, jU]
    exact mem_image_of_mem _ (mem_range_self q)
  · rintro ⟨hq, hh⟩
    obtain ⟨w, ⟨q, rfl⟩, heq⟩ := hq
    have heq' : d.flatten (g q) = y := by rw [← hh, jU] at heq; exact heq
    refine ⟨q, ?_, heq'⟩
    change inner Real (M.v : E3) (g q) = z
    rw [← eeO d, heq', hh]
theorem zz4 (d : alJ M P p e) :
    (⋃ i, range (eYv d i)) =
      Saddle.slice (d.A d.ends.adT) d.ends.adT ∪
      Saddle.slice (d.A d.ends.adM) d.ends.adM := by
  have hr (i) : range (eYv d i) =
      (d.flatten ∘ g) '' range (eeM d.ends (d.labels i)) := by
    change range ((d.flatten ∘ g) ∘ eeM d.ends (d.labels i)) = _
    rw [range_comp]
  have hi : (⋃ i, range (eeM d.ends (d.labels i))) =
      ⋃ j, range (eeM d.ends j) :=
    d.labels.surjective.iUnion_comp (fun j => range (eeM d.ends j))
  simp_rw [hr]
  rw [← image_iUnion, hi, zz2,
    image_union, qqk, qqk]
theorem zz5 (d : alJ M P p e)
    (hg : g ∈ M.tree.leaves) (i : Fin 3) :
    range (eYv d i) = d.C i ∩ d.aKX := by
  rw [mqP]
  have hinj : Injective (d.flatten ∘ g) := d.flatten.injective.comp
    (M.tree.bhS hg).isEmbedding.injective
  change range ((d.flatten ∘ g) ∘ eeM d.ends (d.labels i)) =
    (d.flatten ∘ g) '' aQL d.ends (d.labels i) ∩
    (d.flatten ∘ g) '' {q | inner Real (M.v : E3) (g q) ∈ d.I}
  rw [range_comp, ← image_inter hinj, qql]
  cases d.labels i <;> rfl
theorem zz6
    (d : alJ M P p e) :
    Pairwise (fun i j => Disjoint (range (eYv d i))
      (range (eYv d j))) := by
  have hsub (i) : range (eYv d i) ⊆ d.C i := by
    rintro q ⟨x, rfl⟩
    exact mem_image_of_mem _ (zz1 d.ends _ (mem_range_self x))
  intro i j hij
  exact (qp9 d hij).mono (hsub i) (hsub j)
end Poincare.Manifold.kG.akl.Terminal
end
end
