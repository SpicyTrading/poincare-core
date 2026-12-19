/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part114
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
attribute [local instance] gQa ka2 gQb
def eBf (p : akp) :
    TopologicalSpace.Opens akp :=
  ⟨{q | q ≠ p}, isOpen_ne_fun continuous_id continuous_const⟩
variable {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
theorem aajg (C : ata Q p U) :
    IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := C.image_eq.symm.subset hy
  rw [← C.aHq.isLocalHomeomorphOn.map_nhds_eq hx]
  change C.cover ⁻¹' U ∈ 𝓝 x
  apply Filter.mem_of_superset
    (((eBf p).isOpen.preimage continuous_quotient_mk').mem_nhds hx)
  intro z hz
  exact C.image_eq.subset (Set.mem_image_of_mem C.cover hz)
def eZP (C : ata Q p U) :
    TopologicalSpace.Opens Q := ⟨U, aajg C⟩
theorem aajh
    (C : ata Q p U) :
    ContMDiff (M := eBf p) (M' := eZP C)
      (𝓡 3) (𝓡 3) ∞
      (f5h C :
        eBf p → eZP C) := by
  apply (ContMDiff.subtypeVal_comp_iff (eZP C) _).mp
  intro z
  let x := eZQ z.val
  let s := bJX.localInverseAt x
  have hsz : z.val ∈ s.source := by
    rw [← ka4 z.val]
    exact bJX.apply_self_mem_localInverseAt_source
  have hnon : (Quotient.mk' (s z.val) : akp) ≠ p := by
    rw [bJX.apply_localInverseAt_of_mem hsz]
    exact z.property
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s z.val :=
    (qIh x).contMDiffAt (s.open_source.mem_nhds hsz)
  have hsub : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : eBf p → akp) := contMDiff_subtype_val
  have hc := (C.aHq ⟨s z.val, hnon⟩).contMDiffAt
  apply (hc.comp z (hs.comp z (hsub z))).congr_of_eventuallyEq
  filter_upwards [(s.open_source.preimage hsub.continuous).mem_nhds hsz] with w hw
  have hq : (Quotient.mk' (s w.val) : akp) = w.val :=
    bJX.apply_localInverseAt_of_mem hw
  have hn : (Quotient.mk' (s w.val) : akp) ≠ p := by
    rw [hq]
    exact w.property
  have he : (⟨Quotient.mk' (s w.val), hn⟩ : byA p) = w :=
    Subtype.ext hq
  exact (congrArg (fun q => (f5h C q).val) he).symm.trans
    (qIB C (s w.val) hn)
theorem aaji
    (C : ata Q p U) :
    ContMDiff (M := eZP C) (M' := eBf p)
      (𝓡 3) (𝓡 3) ∞
      ((f5h C).symm :
        eZP C → eBf p) := by
  apply (ContMDiff.subtypeVal_comp_iff (eBf p) _).mp
  intro y
  obtain ⟨x, hx, hxy⟩ := C.image_eq.symm.subset y.property
  let hlocal := C.aHq ⟨x, hx⟩
  let s := hlocal.localInverse
  have hy : y.val ∈ s.source := hxy ▸ hlocal.localInverse_mem_source
  have hsy : s y.val = x := by
    rw [← hxy]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s y.val :=
    hlocal.contmdiffOn_localInverse.contMDiffAt (s.open_source.mem_nhds hy)
  have hsub : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : eZP C → Q) := contMDiff_subtype_val
  have hcomp := (qIi (s y.val)).comp y (hs.comp y (hsub y))
  have hne : (Quotient.mk' (s y.val) : akp) ≠ p := by
    rw [hsy]
    exact hx
  have hev := (hcomp.continuousAt.ne_iff_eventually_ne continuous_const.continuousAt).mp hne
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(s.open_source.preimage hsub.continuous).mem_nhds hy, hev] with z hz hn
  have he : f5h C ⟨Quotient.mk' (s z.val), hn⟩ = z := by
    apply Subtype.ext
    exact (qIB C (s z.val) hn).trans
      (hlocal.localInverse_right_inv hz)
  have hi := congrArg (f5h C).symm he
  rw [Homeomorph.symm_apply_apply] at hi
  exact (congrArg Subtype.val hi).symm
noncomputable def aaeu
    (C : ata Q p U) :
    (eBf p) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (eZP C) where
  toEquiv := (f5h C).toEquiv
  contMDiff_toFun := aajh C
  contMDiff_invFun := aaji C
end PoincareMT.M38
end
