/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part314
local notation:max "Qa" => LocallyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zNU
    (data : ayn M P p e) {y : S2}
    (hy : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 q)) y = 0) :
    inner Real (M.v : E3) (data.toalJ.aa7 y) ∈
        Ioo data.ends.adT data.ends.adM ∨
      inner Real (M.v : E3) (data.toalJ.aa7 y) ∉
        data.toalJ.I := by
  classical
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  let Z := {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0}
  obtain ⟨q₀, h₀, hc₀⟩ :=
    qw0 data.toalJ
  choose q hqK bDc hqc using mu9 data
  have hne (j : Fin 3) : q₀ ≠ q j := by
    intro he
    exact bDc j (he ▸ ⟨h₀.1.le, h₀.2.le⟩)
  let J : Option (Fin 3) → Z
    | none => ⟨q₀, hc₀⟩
    | some j => ⟨q j, hqc j⟩
  have hJ : Injective J := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some k => exact (hne k (congrArg Subtype.val hab)).elim
    | some j =>
      cases b with
      | none => exact (hne j (congrArg Subtype.val hab).symm).elim
      | some k =>
        have he : q j = q k := congrArg Subtype.val hab
        by_cases hjk : j = k
        · exact congrArg some hjk
        · exact (disjoint_left.mp (data.de4 hjk)
            ⟨q j, hqK j, rfl⟩ ⟨q j, he ▸ hqK k, rfl⟩).elim
  let : Finite Z := (j7Z data).1
  let : Fintype Z := Fintype.ofFinite Z
  have hcard : Fintype.card Z ≤ 4 := by
    simpa only [Nat.card_eq_fintype_card] using
      (j7Z data).2
  have hsurj : Surjective J :=
    ((Fintype.bijective_iff_injective_and_card J).mpr ⟨hJ, by
      have hle := Fintype.card_le_of_injective J hJ
      simp only [Fintype.card_option, Fintype.card_fin] at hle ⊢
      omega⟩).2
  obtain ⟨a, ha⟩ := hsurj ⟨y, hy⟩
  cases a with
  | none =>
    have he : q₀ = y := congrArg Subtype.val ha
    exact Or.inl (he ▸ h₀)
  | some j =>
    have he : q j = y := congrArg Subtype.val ha
    exact Or.inr (he ▸ bDc j)
theorem iI5
    (data : ayn M P p e) (q : S2)
    (hq : inner Real (M.v : E3) (data.toalJ.aa7 q) =
        data.ends.adT ∨
      inner Real (M.v : E3) (data.toalJ.aa7 q) =
        data.ends.adM) :
    mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q ≠ 0 := by
  have hab : data.ends.adT < data.ends.adM := by
    rw [data.bYi, data.bYj]
    linarith [data.aIP]
  intro hc
  rcases zNU data hc with hin | hout
  · rcases hq with hq | hq
    · rw [hq] at hin
      exact lt_irrefl _ hin.1
    · rw [hq] at hin
      exact lt_irrefl _ hin.2
  · apply hout
    change _ ∈ Icc _ _
    rcases hq with hq | hq <;> rw [hq]
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
private theorem qw1
    {h : S2 → Real} (hh : Continuous h) {a b : Real} (hab : a ≤ b)
    {q : S2} (hq : h q < a) :
    connectedComponentIn {x | h x ∉ Icc a b} q =
      connectedComponentIn (h ⁻¹' Iio a) q := by
  have hqO : q ∈ {x | h x ∉ Icc a b} := fun hx => hq.not_ge hx.1
  have hsub : connectedComponentIn {x | h x ∉ Icc a b} q ⊆ h ⁻¹' Iio a := by
    intro x hx
    have hconn : IsPreconnected (connectedComponentIn {x | h x ∉ Icc a b} q) :=
      isPreconnected_connectedComponentIn
    exact hconn.gt_of_ne hh.continuousOn
      (fun y hy he => (connectedComponentIn_subset {x | h x ∉ Icc a b} q hy)
        (he ▸ ⟨le_rfl, hab⟩))
      ⟨q, mem_connectedComponentIn hqO, hq⟩ hx
  apply subset_antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hqO) hsub
  · apply connectedComponentIn_mono
    exact fun x hx hi => hx.not_ge hi.1
private theorem qw2
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a : Real} {q : S2} (hq : h q < a)
    (hreg : ∀ x, h x = a → mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0) :
    closure (connectedComponentIn (h ⁻¹' Iio a) q) =
      connectedComponentIn (h ⁻¹' Iic a) q := by
  let : Qa S2 := ChartedSpace.locallyConnectedSpace E2 S2
  have heq := Poincare.Topology.qw3
    (O := univ) isOpen_univ hh.continuous.continuousOn (mem_univ q) hq
    (subset_univ _) (fun x _ hxa => Or.inr (by
      simpa only [hxa] using
        Poincare.Geometry.Manifold.kF9 hh isOpen_univ
          (mem_univ x) (hreg x hxa)))
  simpa only [univ_inter] using heq.symm
theorem f3V
    (data : ayn M P p e) (i : Fin 3) :
    let h : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    (h (data.aZa i) < data.ends.adT ∧
      data.toalJ.a8e i =
        connectedComponentIn (h ⁻¹' Iic data.ends.adT) (data.aZa i)) ∨
    (data.ends.adM < h (data.aZa i) ∧
      data.toalJ.a8e i =
        connectedComponentIn (h ⁻¹' Ici data.ends.adM) (data.aZa i)) := by
  dsimp only
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (data.toalJ.aa7.contMDiff.comp contMDiff_coe_sphere)
  have hab : data.ends.adT ≤ data.ends.adM := by
    rw [data.bYi, data.bYj]
    linarith [data.aIP]
  have aqD : h (data.aZa i) < data.ends.adT ∨
      data.ends.adM < h (data.aZa i) := by
    have hs := data.dGP i
    change ¬ (data.ends.adT ≤ h (data.aZa i) ∧
      h (data.aZa i) ≤ data.ends.adM) at hs
    simpa only [not_and_or, not_le] using hs
  rcases aqD with hlo | hhi
  · refine Or.inl ⟨hlo, ?_⟩
    change closure (connectedComponentIn {x | h x ∉ Icc _ _} _) = _
    rw [qw1 hh.continuous hab hlo]
    exact qw2 hh hlo
      (fun x hx => iI5 data x (Or.inl hx))
  · refine Or.inr ⟨hhi, ?_⟩
    have hneg : {x : S2 | h x ∉ Icc data.ends.adT data.ends.adM} =
        {x | (-h) x ∉ Icc (-data.ends.adM) (-data.ends.adT)} := by
      ext x
      simp only [Pi.neg_apply, mem_ofPred_eq, mem_Icc, neg_le_neg_iff, and_comm]
    change closure (connectedComponentIn {x | h x ∉ Icc _ _} _) = _
    rw [hneg]
    have hcomp := qw1 (h := -h) hh.neg.continuous
      (neg_le_neg hab) (neg_lt_neg hhi)
    rw [hcomp]
    have heq := qw2 (h := -h) hh.neg (neg_lt_neg hhi)
      (fun x hx => by
        have hc := iI5 data x (Or.inr (neg_injective hx))
        change mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0 at hc
        rw [mfderiv_neg]
        exact neg_ne_zero.mpr hc)
    simpa only [preimage, mem_Iic, mem_Ici, Pi.neg_apply, neg_le_neg_iff, h] using heq
private theorem qw4
    {h : S2 → Real} (hh : Continuous h) {K : Set S2} (hK : IsClosed K)
    {a : Real} {p : S2} (hcomp : K = connectedComponentIn (h ⁻¹' Iic a) p)
    {q : S2} (hq : q ∈ frontier K) : h q = a := by
  let : Qa S2 := ChartedSpace.locallyConnectedSpace E2 S2
  have hqK : q ∈ K := hK.closure_eq ▸ hq.1
  have hqc : q ∈ connectedComponentIn (h ⁻¹' Iic a) p := hcomp ▸ hqK
  have hle : h q ≤ a := connectedComponentIn_subset (h ⁻¹' Iic a) p hqc
  apply le_antisymm hle
  by_contra hnot
  have hlt : h q < a := lt_of_not_ge hnot
  have hbase : h ⁻¹' Iic a ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Iio.preimage hh).mem_nhds hlt) (preimage_mono Iio_subset_Iic_self)
  have hnhds := connectedComponentIn_mem_nhds hbase
  rw [← connectedComponentIn_eq hqc, ← hcomp] at hnhds
  exact hq.2 (mem_interior_iff_mem_nhds.mpr hnhds)
theorem f3U
    (data : ayn M P p e) (i : Fin 3) :
    let h : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    (h (data.aZa i) < data.ends.adT ∧
      ∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = data.ends.adT) ∨
    (data.ends.adM < h (data.aZa i) ∧
      ∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = data.ends.adM) := by
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  have hh : Continuous h :=
    (innerSL Real (M.v : E3)).continuous.comp
      (data.toalJ.aa7.contMDiff.continuous.comp continuous_subtype_val)
  have cW (x : E2) (hx : x ∈ sphere (0 : E2) 1) :
      data.am9 i x ∈ frontier (data.toalJ.a8e i) := by
    rw [← data.cir,
      ← (data.am9 i).bF5 (data.cvS i) rfl]
    exact mem_image_of_mem _ hx
  rcases f3V data i with ⟨hlo, heq⟩ | ⟨hhi, heq⟩
  · refine Or.inl ⟨hlo, fun x hx => ?_⟩
    exact qw4 hh isClosed_closure heq (cW x hx)
  · refine Or.inr ⟨hhi, fun x hx => ?_⟩
    have heq' : data.toalJ.a8e i =
        connectedComponentIn ((-h) ⁻¹' Iic (-data.ends.adM)) (data.aZa i) := by
      simpa only [preimage, mem_Iic, mem_Ici, Pi.neg_apply, neg_le_neg_iff, h] using heq
    exact neg_injective (qw4 hh.neg
      isClosed_closure heq' (cW x hx))
theorem zNV
    (data : ayn M P p e) (i : Fin 3) :
    let h : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    ∃ q ∈ data.toalJ.a8e i,
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 ∧
      ((h q < data.ends.adT ∧ IsLocalMin h q ∧
          (∀ x ∈ data.toalJ.a8e i,
            h q ≤ h x ∧ h x ≤ data.ends.adT) ∧
          (∀ x ∈ data.toalJ.a8e i, x ≠ q → h q < h x) ∧
          (∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = data.ends.adT)) ∨
        (data.ends.adM < h q ∧ IsLocalMax h q ∧
          (∀ x ∈ data.toalJ.a8e i,
            data.ends.adM ≤ h x ∧ h x ≤ h q) ∧
          (∀ x ∈ data.toalJ.a8e i, x ≠ q → h x < h q) ∧
          (∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = data.ends.adM))) := by
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (data.toalJ.aa7.contMDiff.comp contMDiff_coe_sphere)
  obtain ⟨q, hqK, bDc, hqc⟩ := mu9 data i
  have huniq : ∀ x ∈ data.am9 i '' closedBall (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = q := by
    obtain ⟨r, hr, hru⟩ := qw5 data i
    intro x hx hxc
    exact (hru x ⟨data.cir i ▸ hx, hxc⟩).trans (hru q ⟨hqK, hqc⟩).symm
  have hqD : q ∈ data.am9 i '' closedBall (0 : E2) 1 := data.cir i ▸ hqK
  have hab : data.ends.adT ≤ data.ends.adM := by
    rw [data.bYi, data.bYj]
    linarith [data.aIP]
  refine ⟨q, hqK, hqc, ?_⟩
  rcases f3U data i with ⟨hlo, fq⟩ | ⟨hhi, fq⟩
  · have heq := (f3V data i).resolve_right
      (fun j4 => (not_lt_of_ge (hlo.le.trans hab)) j4.1)
    have hle : h q ≤ data.ends.adT :=
      connectedComponentIn_subset (h ⁻¹' Iic data.ends.adT) (data.aZa i) (heq.2 ▸ hqK)
    have hlt : h q < data.ends.adT := by
      apply lt_of_le_of_ne hle
      intro he
      exact bDc ⟨he.ge, hle.trans hab⟩
    obtain ⟨hmin, hbounds, hstrict, _⟩ := eAs hh
      (data.am9 i) (data.cvS i) hqD hlt fq huniq
    refine Or.inl ⟨hlt, hmin, ?_, ?_, fq⟩
    · simpa only [data.cir] using hbounds
    · simpa only [data.cir] using hstrict
  · have heq := (f3V data i).resolve_left
      (fun jG => (not_lt_of_ge (hab.trans hhi.le)) jG.1)
    have hle : data.ends.adM ≤ h q :=
      connectedComponentIn_subset (h ⁻¹' Ici data.ends.adM) (data.aZa i) (heq.2 ▸ hqK)
    have hlt : data.ends.adM < h q := by
      apply lt_of_le_of_ne hle
      intro he
      exact bDc ⟨hab.trans hle, he.ge⟩
    have zNW : ∀ x ∈ data.am9 i '' closedBall (0 : E2) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real) (-h) x = 0 → x = q := by
      intro x hx hxc
      exact huniq x hx (by simpa only [mfderiv_neg, neg_eq_zero] using hxc)
    obtain ⟨hmin, hbounds, hstrict, _⟩ := eAs hh.neg
      (data.am9 i) (data.cvS i) hqD (neg_lt_neg hlt)
      (fun x hx => congrArg Neg.neg (fq x hx)) zNW
    refine Or.inr ⟨hlt, ?_, ?_, ?_, fq⟩
    · simpa only [neg_neg] using hmin.neg
    · intro x hx
      have hb := hbounds x (data.cir i ▸ hx)
      exact ⟨neg_le_neg_iff.mp hb.2, neg_le_neg_iff.mp hb.1⟩
    · intro x hx hxq
      exact neg_lt_neg_iff.mp (hstrict x (data.cir i ▸ hx) hxq)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Qa S2 := ChartedSpace.locallyConnectedSpace E2 S2
theorem zBy
    {X : Type*} [TopologicalSpace X] [Qa X]
    {O : Set X} (hO : IsOpen O) (p : X) :
    closure (connectedComponentIn O p) ∩ Oᶜ = frontier (connectedComponentIn O p) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hn⟩
    exact ⟨hx, fun hi => hn (connectedComponentIn_subset O p (interior_subset hi))⟩
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have hf := Poincare.Topology.gI1 hO p hx
    change x ∉ O
    simpa only [hO.interior_eq] using hf.2
theorem zBz
    {h : S2 → Real} (hh : Continuous h) (a b : Real) (p : S2) :
    closure (connectedComponentIn {q | h q ∉ Icc a b} p) ∩ h ⁻¹' Icc a b =
      frontier (connectedComponentIn {q | h q ∉ Icc a b} p) := by
  have hO : IsOpen {q : S2 | h q ∉ Icc a b} :=
    (isClosed_Icc.preimage hh).isOpen_compl
  simpa only [compl_ofPred, not_not, preimage] using
    zBy hO p
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qqY (d : alJ M P p e) :
    d.aqh = (fun q : S2 => d.flatten (d.aa7 q)) ''
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∈ d.I} := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  ext y
  constructor
  · intro hy
    obtain ⟨z, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hz, hy⟩ := mem_iUnion.mp hy
    change Saddle.toE3 (Saddle.toE2 y) z ∈
      d.flatten '' (d.aa7 '' sphere (0 : E3) 1) ∧ y 2 = z at hy
    obtain ⟨w, ⟨q, hq, rfl⟩, hw⟩ := hy.1
    have heq : d.flatten (d.aa7 q) = y := by
      rw [← hy.2] at hw
      exact hw.trans (jU y)
    refine ⟨⟨q, hq⟩, ?_, heq⟩
    change inner Real (M.v : E3) (d.aa7 q) ∈ d.I
    rw [← eeO d, heq, hy.2]
    exact hz
  · rintro ⟨q, hq, rfl⟩
    refine mem_iUnion_of_mem (d.flatten (d.aa7 q) 2) (mem_iUnion_of_mem ?_ ?_)
    · rwa [eeO]
    · change Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q)))
        (d.flatten (d.aa7 q) 2) ∈
        d.flatten '' (d.aa7 '' sphere (0 : E3) 1) ∧ _
      refine ⟨?_, rfl⟩
      rw [jU]
      exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
theorem zBA
    (d : alJ M P p e) (i : Fin 3)
    (m : OpenPartialHomeomorph E2 S2) (hs : closedBall 0 1 ⊆ m.source)
    (hms : ContMDiffOn (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ m.symm m.target)
    (hopen : m '' ball 0 1 = connectedComponentIn
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} (d.aZa i)) :
    d.awq i ∩ d.aqh =
      (fun x => d.flatten (d.aa7 (m x))) '' sphere (0 : E2) 1 := by
  let h : S2 → Real := fun q => inner Real (M.v : E3) (d.aa7 q)
  have hh : Continuous h := (innerSL Real (M.v : E3)).continuous.comp
    (d.aa7.continuous.comp continuous_subtype_val)
  have fq : d.a8e i ∩ {q : S2 | h q ∈ d.I} =
      m '' sphere (0 : E2) 1 := by
    change closure (connectedComponentIn
      {q : S2 | h q ∉ Icc d.ends.adT d.ends.adM} (d.aZa i)) ∩
      h ⁻¹' Icc d.ends.adT d.ends.adM = _
    rw [zBz hh]
    change frontier (connectedComponentIn
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} (d.aZa i)) = _
    rw [← hopen, bBe.dcV zero_lt_one m hs hms hmi]
  rw [qqY]
  let F : S2 → E3 := fun q => d.flatten (d.aa7 q)
  have hi : Injective F := d.flatten.injective.comp
    (d.aa7.injective.comp Subtype.val_injective)
  change F '' d.a8e i ∩ F '' {q : S2 | h q ∈ d.I} = _
  rw [← image_inter hi, fq, image_image]
end Poincare.Manifold.kG.akl.Terminal
end
end
