/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.SetTheory.Cardinal.Finite
import PoincareCore.Part055
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
private theorem zLg {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph E2 M) {r : Real} (hr : 0 < r)
    (hrs : agC r ⊆ e.source) :
    frontier (e '' aiU r) ⊆ e '' (agC r \ aiU r) := by
  have hcompact : IsCompact (e '' agC r) :=
    (gNM hr.le).image_of_continuousOn (e.continuousOn.mono hrs)
  have hclosed : closure (e '' aiU r) ⊆ e '' agC r :=
    closure_minimal (image_mono (bJP r)) hcompact.isClosed
  have hopen := e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)
  intro q hq
  have hqc := hclosed (frontier_subset_closure hq)
  obtain ⟨x, hx, rfl⟩ := hqc
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  intro hxo
  exact (hopen.frontier_eq ▸ hq).2 (mem_image_of_mem e hxo)
theorem iIU
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (_he0 : 0 ∈ e.source) (hep : e 0 = p)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
      let C := connectedComponentIn (h ⁻¹' {h p}) p
      let K := C \ e '' aiU r
      Function.Injective (fun i : Fin 2 × Fin 2 => e (contact r i)) ∧
      K ∩ e '' agC r = range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∧
      IsCompact K ∧
      (∀ q ∈ K, mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0) ∧
      (∀ q ∈ K, ∃ i : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn K q) ∧
      Finite (ConnectedComponents K) := by
  classical
  let C := connectedComponentIn (h ⁻¹' {h p}) p
  let V := e '' aiU r
  let K := C \ V
  have hopen : IsOpen V := e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)
  have hpL : p ∈ h ⁻¹' {h p} := rfl
  have hpC : p ∈ C := mem_connectedComponentIn hpL
  have hpV : p ∈ V := hep ▸ mem_image_of_mem e (mur hr)
  have hC : IsCompact C := by
    let L := h ⁻¹' {h p}
    let : CompactSpace L :=
      isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hh.continuous).isCompact
    rw [show C = connectedComponentIn L p from rfl, connectedComponentIn_eq_image hpL]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hpL
  have mD : e '' (agC r ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2}) ⊆ C := by
    simpa only [hep] using muq e hr hrs zF
  have axW (i : Fin 2 × Fin 2) : e (contact r i) ∈ K ∩ e '' agC r := by
    have hi := c3N hr i
    have his := hrs hi.1.1
    refine ⟨⟨mD ⟨_, ⟨hi.1.1, hi.2⟩, rfl⟩, ?_⟩,
      mem_image_of_mem e hi.1.1⟩
    rintro ⟨x, hx, heq⟩
    have hxs := hrs (bJP r hx)
    have hxi := e.injOn hxs his heq
    exact hi.1.2 (hxi ▸ hx)
  have fq : K ∩ e '' agC r =
      range (fun i : Fin 2 × Fin 2 => e (contact r i)) := by
    ext q
    constructor
    · rintro ⟨hqK, x, hx, rfl⟩
      have hqx : x 0 ^ 2 = x 1 ^ 2 := by
        have cyg := connectedComponentIn_subset (h ⁻¹' {h p}) p hqK.1
        change h (e x) = h p at cyg
        rw [zF x (hrs hx)] at cyg
        linarith
      have hxo : x ∉ aiU r := fun bcT => hqK.2 ⟨x, bcT, rfl⟩
      have hxi : x ∈ range (contact r) :=
        iG1 hr ▸ (show x ∈
          (agC r \ aiU r) ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2}
          from ⟨⟨hx, hxo⟩, hqx⟩)
      obtain ⟨i, rfl⟩ := hxi
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact axW i
  have aph : ∀ q ∈ K, ∃ i : Fin 2 × Fin 2,
      e (contact r i) ∈ connectedComponentIn K q := by
    intro q hq
    obtain ⟨y, hy, auv⟩ :=
      Poincare.Topology.qvD
        hC hconn hopen ⟨p, hpC, hpV⟩ hq
    have hyK := connectedComponentIn_subset K q hy
    obtain ⟨x, hx, heq⟩ := zLg e hr hrs auv
    have bgC : y ∈ K ∩ e '' agC r := ⟨hyK, x, hx.1, heq⟩
    rw [fq] at bgC
    obtain ⟨i, rfl⟩ := bgC
    exact ⟨i, hy⟩
  have hfinite : Finite (ConnectedComponents K) := by
    let j : Fin 2 × Fin 2 → K := fun i => ⟨e (contact r i), (axW i).1⟩
    apply Finite.of_surjective (fun i => ConnectedComponents.mk (j i))
    intro Z
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe Z
    obtain ⟨i, hi⟩ := aph q q.property
    refine ⟨i, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    rw [connectedComponentIn_eq_image q.property] at hi
    obtain ⟨y, hy, heq⟩ := hi
    have hyj : y = j i := Subtype.ext heq
    exact hyj ▸ hy
  refine ⟨?_, fq, hC.diff hopen, ?_, aph, hfinite⟩
  · intro i j hij
    exact qvA hr (e.injOn (hrs (c3N hr i).1.1)
      (hrs (c3N hr j).1.1) hij)
  · intro q hq hc
    have cyg := connectedComponentIn_subset (h ⁻¹' {h p}) p hq.1
    have hqp := hunique q cyg hc
    exact hq.2 (hqp ▸ hpV)
end Poincare.Manifold.kG.ahp
end
end
