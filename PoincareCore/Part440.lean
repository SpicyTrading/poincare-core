/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import PoincareCore.Part437
import PoincareCore.Part438
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Diffeomorph
local notation:max "Qd" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem avV.ac7x :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      ∀ (C : nJ g), C ∈ H.caps →
      (H.X ∩ C.carrier).Nonempty →
      let U (D : aaz g C.epsilon) : Set M :=
        ⋃ i ∈ D.shape.active, (D.b9 i).carrier
      let Stop (b : ℤ) (D : aaz g C.epsilon) : Prop :=
        H.X ⊆ C.carrier ∪ U D ∨
          ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
            y ∈ C1.core ∧ y ∉ C.carrier ∪ U D ∧
              y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹)
      ∃ (b : ℕ → ℤ) (D : ℕ → aaz g C.epsilon),
        b 0 = 0 ∧ (D 0).b9 = (fun _ : ℤ => C.j9) ∧
        (∀ n, (D n).shape = ae6.finite 0 (b n)) ∧
        (∀ n, (D n).axq = insert C.j9 H.vP) ∧
        Monotone b ∧
        (∀ n, ∀ i ∈ (D n).shape.active,
          (D (n + 1)).b9 i = (D n).b9 i) ∧
        (∀ n, (D n).b9 0 = C.j9) ∧
        (∀ n, ∀ i ∈ (D n).shape.active, ((D n).b9 i).IsSeparating) ∧
        (∀ n, ∀ i ∈ (D n).shape.active, 0 < i →
          ((D n).b9 i).center ∈ H.X \ C.carrier) ∧
        (∀ n, ∀ i ∈ (D n).shape.active, i + 1 ∈ (D n).shape.active →
          closure (((D n).b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
              ((D n).b9 (i + 1)).carrier ∧
            closure (((D n).b9 (i + 1)).region
                (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ ((D n).b9 i).carrier) ∧
        (∀ n, ∀ i ∈ (D n).shape.active, i + 1 ∈ (D n).shape.active →
          ((D n).b9 (i + 1)).center ∈
              closure (((D n).b9 i).region 0 C.epsilon⁻¹) ∧
            ((D n).b9 (i + 1)).center ∉ ((D n).b9 i).carrier) ∧
        (∀ n, Stop (b n) (D n) → b (n + 1) = b n ∧ D (n + 1) = D n) ∧
        (∀ n, ¬ Stop (b n) (D n) → b (n + 1) = b n + 1) := by
  classical
  obtain ⟨oB, hpos, hcap, bLA⟩ :=
    nJ.ac7E.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H he C hC nZ
  dsimp only
  have heC : C.epsilon ≤ oB := by
    rw [H.aPS C hC]
    exact he
  let S : Set (d9 g) := insert C.j9 H.vP
  have z5 : C.j9 ∈ S := mem_insert _ _
  have hepsilon : ∀ N ∈ S, N.epsilon = C.epsilon := by
    intro N hN
    rcases mem_insert_iff.mp hN with rfl | hN
    · exact C.afa
    · exact (H.aR8 N hN).trans (H.aPS C hC).symm
  let U (D : aaz g C.epsilon) : Set M :=
    ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let Stop (b : ℤ) (D : aaz g C.epsilon) : Prop :=
    H.X ⊆ C.carrier ∪ U D ∨
      ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
        y ∈ C1.core ∧ y ∉ C.carrier ∪ U D ∧
          y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹)
  let Good (b : ℤ) (D : aaz g C.epsilon) : Prop :=
    0 ≤ b ∧ D.shape = ae6.finite 0 b ∧ D.axq = S ∧
      D.b9 0 = C.j9 ∧
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) ∧
      (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∈ H.X \ C.carrier) ∧
      (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
      (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C.epsilon⁻¹) ∧
          (D.b9 (i + 1)).center ∉ (D.b9 i).carrier)
  have hnext (b : ℤ) (D : aaz g C.epsilon) (adX : Good b D) :
      ∃ (b' : ℤ) (E : aaz g C.epsilon),
        Good b' E ∧ b ≤ b' ∧
          (∀ i ∈ D.shape.active, E.b9 i = D.b9 i) ∧
          (Stop b D → b' = b ∧ E = D) ∧
          (¬ Stop b D → b' = b + 1) := by
    by_cases hstop : Stop b D
    · refine ⟨b, D, adX, le_rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro hnot
      exact False.elim (hnot hstop)
    · rcases adX with ⟨hb, hshape, hsource, hstart, hsep, akf,
        aG2, bcq⟩
      have cf0 : ¬ H.X ⊆ C.carrier ∪ U D := fun h => hstop (Or.inl h)
      have ac7H : (H.X ∩ (C.carrier ∪ U D)).Nonempty := by
        obtain ⟨x, hxX, hxC⟩ := nZ
        exact ⟨x, hxX, Or.inl hxC⟩
      obtain ⟨y, hyX, aoF, auv⟩ :=
        C.ac7o D hshape hstart aG2
          H.bho.isPreconnected ac7H cf0
      have ach : ∃ N ∈ H.vP, N.center = y := by
        rcases H.cAT y hyX with ach | ⟨C1, hC1, aMC⟩
        · exact ach
        · exact False.elim (hstop (Or.inr ⟨C1, hC1, y, hyX, aMC, aoF, auv⟩))
      obtain ⟨N, hN, hNc⟩ := ach
      have hNS : N ∈ S := mem_insert_of_mem _ hN
      obtain ⟨R, E, _, aeG, e53, bWQ, e54, ac7I,
        ac7J, _, nni⟩ :=
        bLA C D hshape heC hstart hsep
          (fun i hi hi0 => (akf i hi hi0).2) aG2 N
          (by rw [hsource]; exact hNS) (hepsilon N hNS)
          (by simpa only [hNc] using auv)
          (by simpa only [hNc] using aoF)
      have aaD (i : ℤ) : i ∈ D.shape.active ↔ 0 ≤ i ∧ i ≤ b := by
        rw [hshape]
        rfl
      have rO4 : b ∈ D.shape.active := (aaD b).mpr ⟨hb, le_rfl⟩
      have hRc : R.center = y := aeG.2.2.1.trans hNc
      have i5k : E.b9 (b + 1) = R := by rw [e54, Function.update_self]
      have cJT (i : ℤ) (hi : i ∈ D.shape.active) : E.b9 i = D.b9 i := by
        have hib : i ≤ b := ((aaD i).mp hi).2
        have hine : i ≠ b + 1 := by omega
        rw [e54, Function.update_of_ne hine]
      have ac7K : ∀ i ∈ E.shape.active, 0 < i →
          (E.b9 i).center ∈ H.X \ C.carrier := by
        intro i hi hi0
        rw [e53] at hi
        change 0 ≤ i ∧ i ≤ b + 1 at hi
        rcases hi with ⟨c3J, f2I⟩
        by_cases dKI : i = b + 1
        · rw [dKI, i5k, hRc]
          exact ⟨hyX, fun hx => aoF (Or.inl hx)⟩
        · have hio : i ∈ D.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          rw [cJT i hio]
          exact akf i hio hi0
      have ac7L : ∀ i ∈ E.shape.active, i + 1 ∈ E.shape.active →
          (E.b9 (i + 1)).center ∈ closure ((E.b9 i).region 0 C.epsilon⁻¹) ∧
            (E.b9 (i + 1)).center ∉ (E.b9 i).carrier := by
        intro i hi hi1
        rw [e53] at hi hi1
        change 0 ≤ i ∧ i ≤ b + 1 at hi
        change 0 ≤ i + 1 ∧ i + 1 ≤ b + 1 at hi1
        rcases hi with ⟨c3J, f2I⟩
        rcases hi1 with ⟨ac7M, rO5⟩
        by_cases hib : i = b
        · rw [hib, i5k, cJT b rO4, hRc]
          exact ⟨auv,
            fun hx => aoF (Or.inr (mem_iUnion₂.mpr ⟨b, rO4, hx⟩))⟩
        · have hio : i ∈ D.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          have aOy : i + 1 ∈ D.shape.active :=
            (aaD (i + 1)).mpr ⟨ac7M, by omega⟩
          rw [cJT i hio, cJT (i + 1) aOy]
          exact bcq i hio aOy
      have ac7N : Good (b + 1) E :=
        ⟨by omega, e53, bWQ.trans hsource, ac7I, ac7J,
          ac7K, nni, ac7L⟩
      refine ⟨b + 1, E, ac7N, by omega, cJT, ?_, fun _ => rfl⟩
      intro hyes
      exact False.elim (hstop hyes)
  let State := {s : ℤ × aaz g C.epsilon // Good s.1 s.2}
  let Step (s t : State) : Prop :=
    s.1.1 ≤ t.1.1 ∧
      (∀ i ∈ s.1.2.shape.active, t.1.2.b9 i = s.1.2.b9 i) ∧
      (Stop s.1.1 s.1.2 → t.1.1 = s.1.1 ∧ t.1.2 = s.1.2) ∧
      (¬ Stop s.1.1 s.1.2 → t.1.1 = s.1.1 + 1)
  have aeV (s : State) : ∃ t : State, Step s t := by
    obtain ⟨b', E, adX, hle, alI, nT, ePh⟩ :=
      hnext s.1.1 s.1.2 s.2
    exact ⟨⟨(b', E), adX⟩, hle, alI, nT, ePh⟩
  have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
      (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
    change 0 ≤ i ∧ i ≤ 0 at hi
    change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
    omega
  let D0 : aaz g C.epsilon := {
    shape := .finite 0 0
    b9 := fun _ => C.j9
    axq := S
    selected := by
      intro _ _
      refine ⟨C.j9, z5, rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => C.afa
    boJ := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    aX5 := fun _ hi hi1 => (af9 hi hi1).elim
    aBY := fun _ hi hi1 => (af9 hi hi1).elim
    aGi := fun _ hi hi1 => (af9 hi hi1).elim
    bcp := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    bkI := fun _ hi hi1 => (af9 hi hi1).elim }
  have hD0 : Good 0 D0 := by
    refine ⟨le_rfl, rfl, rfl, rfl, fun _ _ => C.kwn, ?_, ?_, ?_⟩
    · intro i hi hi0
      change 0 ≤ i ∧ i ≤ 0 at hi
      omega
    · intro _ hi hi1
      exact (af9 hi hi1).elim
    · intro _ hi hi1
      exact (af9 hi hi1).elim
  let seed : State := ⟨(0, D0), hD0⟩
  choose step hstep using aeV
  let seq : ℕ → State := fun n => step^[n] seed
  have hsucc (n : ℕ) : seq (n + 1) = step (seq n) :=
    Function.iterate_succ_apply' step n seed
  have hseq (n : ℕ) : Step (seq n) (seq (n + 1)) := by
    rw [hsucc]
    exact hstep (seq n)
  exact ⟨fun n => (seq n).1.1, fun n => (seq n).1.2, rfl, rfl,
    fun n => (seq n).2.2.1, fun n => (seq n).2.2.2.1,
    monotone_nat_of_le_succ (fun n => (hseq n).1),
    fun n => (hseq n).2.1, fun n => (seq n).2.2.2.2.1,
    fun n => (seq n).2.2.2.2.2.1, fun n => (seq n).2.2.2.2.2.2.1,
    fun n => (seq n).2.2.2.2.2.2.2.1, fun n => (seq n).2.2.2.2.2.2.2.2,
    fun n => (hseq n).2.2.1, fun n => (hseq n).2.2.2⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.rPo :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C : nJ g) (D : aaz g C.epsilon) {b : ℤ},
      D.shape = ae6.finite 0 b →
      C.epsilon ≤ oB →
      D.b9 0 = C.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C.carrier) →
      let U : TopologicalSpace.Opens M :=
        ⟨C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
          C.rO.union
            (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
      let V : TopologicalSpace.Opens M := ⟨C.carrier, C.rO⟩
      ∃ d : Diffeomorph (𝓡 3) (𝓡 3) U V ∞,
        (∀ x : U, x.val ∈ C.vQ ∪
            C.j9.region (-C.epsilon⁻¹) 0 → (d x).val = x.val) ∧
        (∀ y : V, y.val ∈ C.vQ ∪
            C.j9.region (-C.epsilon⁻¹) 0 → (d.symm y).val = y.val) := by
  obtain ⟨oB, hpos, hcap, lC⟩ :=
    aaz.ac8z.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g C D b hshape hepsilon hstart hsep hout
  classical
  let T : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let N := C.j9
  let L := C.epsilon⁻¹
  let W : Set M := C.vQ ∪ N.region (-L) 0
  let U : TopologicalSpace.Opens M :=
    ⟨C.carrier ∪ T, C.rO.union
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
  let V : TopologicalSpace.Opens M := ⟨C.carrier, C.rO⟩
  change ∃ d : Diffeomorph (𝓡 3) (𝓡 3) U V ∞,
    (∀ x : U, x.val ∈ W → (d x).val = x.val) ∧
    (∀ y : V, y.val ∈ W → (d.symm y).val = y.val)
  have hb : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hb⟩
  have fO : ∀ i ∈ D.shape.active, (0 : ℤ) ≤ i := by
    intro i hi
    rw [hshape] at hi
    exact hi.1
  have hinter : C.carrier ∩ T = N.carrier :=
    C.i5i D hzero fO hstart hout
  have hNT : N.carrier ⊆ T := by
    intro x hx
    exact (show x ∈ C.carrier ∩ T from hinter.symm ▸ hx).2
  have lP : C.vQ = C.carrier \ N.carrier := C.al8
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have amu : IsOpen W :=
    (C.bNQ ⟨neg_lt_zero.mpr hL, hL⟩).2.1
  have hWC : W ⊆ C.carrier := by
    rintro x (hx | hx)
    · exact (lP ▸ hx).1
    · exact C.aoh hx.1
  have hWN : W ∩ N.carrier = N.region (-L) 0 := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxN⟩
      · exact ((lP ▸ hx).2 hxN).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hx.1⟩
  have hWT : W ∩ T = N.region (-L) 0 := by
    ext x
    constructor
    · rintro ⟨hxW, hxT⟩
      have hxN : x ∈ N.carrier := hinter ▸ ⟨hWC hxW, hxT⟩
      exact hWN ▸ ⟨hxW, hxN⟩
    · intro hx
      exact ⟨Or.inr hx, hNT hx.1⟩
  have dUY : W ∪ N.carrier = C.carrier := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact hWC hx
      · exact C.aoh hx
    · intro x hx
      by_cases hxN : x ∈ N.carrier
      · exact Or.inr hxN
      · exact Or.inl (Or.inl (lP.symm ▸ ⟨hx, hxN⟩))
  have bjv : W ∪ T = C.carrier ∪ T := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact Or.inl (hWC hx)
      · exact Or.inr hx
    · rintro x (hx | hx)
      · rcases (show x ∈ W ∪ N.carrier from dUY.symm ▸ hx) with hxW | hxN
        · exact Or.inl hxW
        · exact Or.inr (hNT hxN)
      · exact Or.inr hx
  obtain ⟨Q, hQs, hQt, hQ, hQi, a16, _⟩ :=
    lC D hshape hepsilon hsep
  change Q.source = T at hQs
  have hQtN : Q.target = N.carrier := by simpa only [hstart] using hQt
  have ac8B : EqOn (Q : M → M) id (N.region (-L) 0) := by
    simpa only [hstart] using a16
  have hNc : N.center ∈ N.carrier :=
    N.abQ N.aay
  let hU : Nonempty U := ⟨⟨N.center, Or.inl (C.aoh hNc)⟩⟩
  let hV : Nonempty V := ⟨⟨N.center, C.aoh hNc⟩⟩
  let I : OpenPartialHomeomorph M M := OpenPartialHomeomorph.ofSet W amu
  let J : OpenPartialHomeomorph M M :=
    OpenPartialHomeomorph.ofSet N.carrier N.rO
  have hI : ContMDiffOn (𝓡 3) (𝓡 3) ∞ I I.source := contMDiff_id.contMDiffOn
  have hIi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ I.symm I.target := contMDiff_id.contMDiffOn
  have hJ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source := contMDiff_id.contMDiffOn
  have hJi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J.symm J.target := contMDiff_id.contMDiffOn
  have ebj (A : TopologicalSpace.Opens M) (hA : Nonempty A)
      (e : OpenPartialHomeomorph M M) (hsub : e.source ⊆ (A : Set M))
      (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
      (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
      let er := e.subtypeRestr hA
      er.source = (Subtype.val : A → M) ⁻¹' e.source ∧
      er.target = e.target ∧
      (er : A → M) = (fun x => e x.val) ∧
      (∀ z ∈ er.target, (er.symm z).val = e.symm z) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ er er.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ er.symm er.target := by
    let er := e.subtypeRestr hA
    have hrs : er.source = (Subtype.val : A → M) ⁻¹' e.source :=
      e.subtypeRestr_source hA
    have hrt : er.target = e.target := by
      change (e.subtypeRestr hA).target = e.target
      rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
        A.openPartialHomeomorphSubtypeCoe_target]
      exact inter_eq_left.mpr (fun z hz => hsub (e.map_target hz))
    have hri (z : M) (hz : z ∈ er.target) : (er.symm z).val = e.symm z :=
      e.subtypeRestr_symm_apply hA hz
    refine ⟨hrs, hrt, rfl, hri, ?_, ?_⟩
    · exact hf.comp contMDiff_subtype_val.contMDiffOn (fun x hx => hrs ▸ hx)
    · have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞
          (Subtype.val ∘ er.symm) er.target :=
        (hi.mono (fun _ hz => hrt ▸ hz)).congr hri
      intro z hz
      exact (ContMDiffWithinAt.subtypeVal_comp_iff A er.symm er.target z).mp (hcomp z hz)
  let e0 := I.subtypeRestr hU
  let e1 := Q.subtypeRestr hU
  let c0 := I.subtypeRestr hV
  let c1 := J.subtypeRestr hV
  obtain ⟨e6b, cXo, g55, e6c, he0, dAo⟩ := ebj U hU I
    (fun x hx => Or.inl (hWC hx)) hI hIi
  obtain ⟨e6d, i5x, rPp, _, he1, nnO⟩ := ebj U hU Q
    (fun x hx => Or.inr (hQs ▸ hx)) hQ hQi
  obtain ⟨i5y, e6e, rPq, eC4, hc0, e0I⟩ := ebj V hV I hWC hI hIi
  obtain ⟨kww, kwx, rPr, _, hc1, hci1⟩ :=
    ebj V hV J C.aoh hJ hJi
  change e0.source = (Subtype.val : U → M) ⁻¹' W at e6b
  change e0.target = W at cXo
  change (e0 : U → M) = Subtype.val at g55
  change ∀ z ∈ e0.target, (e0.symm z).val = z at e6c
  change e1.source = (Subtype.val : U → M) ⁻¹' Q.source at e6d
  change e1.target = Q.target at i5x
  rw [hQs] at e6d
  rw [hQtN] at i5x
  change c0.source = (Subtype.val : V → M) ⁻¹' W at i5y
  change c0.target = W at e6e
  change (c0 : V → M) = Subtype.val at rPq
  change ∀ z ∈ c0.target, (c0.symm z).val = z at eC4
  change c1.source = (Subtype.val : V → M) ⁻¹' N.carrier at kww
  change c1.target = N.carrier at kwx
  change (c1 : V → M) = Subtype.val at rPr
  have eS0 : e0.source ∪ e1.source = univ := by
    rw [e6b, e6d, ← preimage_union, bjv]
    exact eq_univ_of_forall (fun x => x.property)
  have dDR : c0.source ∪ c1.source = univ := by
    rw [i5y, kww, ← preimage_union, dUY]
    exact eq_univ_of_forall (fun x => x.property)
  have aMX : (e0.symm.trans e1).source = W ∩ T := by
    ext z
    change (z ∈ e0.target ∧ e0.symm z ∈ e1.source) ↔ z ∈ W ∩ T
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨cXo ▸ hz, ?_⟩
      rw [e6d] at hx
      change (e0.symm z).val ∈ T at hx
      rwa [e6c z hz] at hx
    · rintro ⟨hzW, hzT⟩
      have hz : z ∈ e0.target := cXo.symm ▸ hzW
      refine ⟨hz, ?_⟩
      rw [e6d]
      change (e0.symm z).val ∈ T
      rw [e6c z hz]
      exact hzT
  have bmz : (c0.symm.trans c1).source = W ∩ N.carrier := by
    ext z
    change (z ∈ c0.target ∧ c0.symm z ∈ c1.source) ↔ z ∈ W ∩ N.carrier
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨e6e ▸ hz, ?_⟩
      rw [kww] at hx
      change (c0.symm z).val ∈ N.carrier at hx
      rwa [eC4 z hz] at hx
    · rintro ⟨hzW, hzN⟩
      have hz : z ∈ c0.target := e6e.symm ▸ hzW
      refine ⟨hz, ?_⟩
      rw [kww]
      change (c0.symm z).val ∈ N.carrier
      rw [eC4 z hz]
      exact hzN
  have adx : OpenPartialHomeomorph.EqOnSource
      (e0.symm.trans e1) (c0.symm.trans c1) := by
    refine ⟨?_, ?_⟩
    · rw [aMX, bmz, hWT, hWN]
    · intro z hz
      have hz0 : z ∈ e0.target := hz.1
      have kRx : z ∈ c0.target := e6e.symm ▸ (cXo ▸ hz0)
      have ac8C : z ∈ N.region (-L) 0 := by
        rw [← hWT, ← aMX]
        exact hz
      change e1 (e0.symm z) = c1 (c0.symm z)
      rw [rPp, rPr]
      change Q (e0.symm z).val = (c0.symm z).val
      rw [e6c z hz0, eC4 z kRx]
      exact ac8B ac8C
  obtain ⟨d, hd0, _, nnP, _⟩ :=
    OpenPartialHomeomorph.rPs e0 e1 c0 c1
      eS0 dDR (cXo.trans e6e.symm) (i5x.trans kwx.symm)
      he0 he1 dAo nnO hc0 hc1 e0I hci1 adx
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    have hx0 : x ∈ e0.source := e6b.symm ▸ hx
    have hz : e0 x ∈ c0.target :=
      (cXo.trans e6e.symm) ▸ e0.map_source hx0
    have h := congrArg (Subtype.val : V → M) (hd0 hx0)
    change (d x).val = (c0.symm (e0 x)).val at h
    exact h.trans ((eC4 (e0 x) hz).trans (congrFun g55 x))
  · intro y hy
    have hy0 : y ∈ c0.source := i5y.symm ▸ hy
    have hz : c0 y ∈ e0.target :=
      (e6e.trans cXo.symm) ▸ c0.map_source hy0
    have h := congrArg (Subtype.val : U → M) (nnP hy0)
    change (d.symm y).val = (e0.symm (c0 y)).val at h
    exact h.trans ((e6c (c0 y) hz).trans (congrFun rPq y))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
set_option maxHeartbeats 600000 in
theorem axp.ac7O :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := H.epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure (B.region 0 L) → R.center ∉ U →
          (∀ t ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier (N.region (-L) t)) →
          ∀ (P : d9 g), P ∈ H.vP →
            P.center ∈ H.X ∩ N.region (-L) (-(4 * L / 5)) →
            let v := (N.dD P.center).2
            let c := -(17 * L / 20) - v
            ∃ (Q Rh : d9 g) (w : M)
              (f hN hR : aZ → ℝ)
              (lo : ℤ → ℝ) (rlo rhi : ℝ),
              let V := (U ∪ R.carrier) ∪ Q.carrier
              (Q = P ∨ Q = P.reverse) ∧
              (Rh = R ∨ Rh = R.reverse) ∧
              Q.epsilon = H.epsilon ∧ Rh.epsilon = H.epsilon ∧
              w ∈ N.carrier ∩ Rh.carrier ∩ Q.carrier ∧
              (N.dD w).2 < -(999 * L / 1000) ∧
              -(L / 20) < (Rh.dD w).2 ∧
              |(Q.dD w).2 -
                ((N.dD w).2 - v)| ≤ 21 * L / 10000 ∧
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) w
                (Rh.aMA w) ∧
              0 < Q.scale * mvfderiv (𝓡 3)
                (fun x => (Q.dD x).2) w
                (N.aMA w) ∧
              ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
              (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) ∧
              Set.range (fun q : aZ =>
                B.cO (q, 3 * L / 4)) =
                Set.range (fun q : aZ =>
                  Rh.cO (q, f q)) ∧
              ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hN ∧
              (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) ∧
              Set.range (fun q : aZ =>
                N.cO (q, hN q)) =
                Set.range (fun q : aZ => Q.cO (q, c)) ∧
              ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hR ∧
              (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) ∧
              Set.range (fun q : aZ =>
                Rh.cO (q, hR q)) =
                Set.range (fun q : aZ =>
                  Q.cO (q, c - L / 4)) ∧
              (∀ (q : aZ) (s : ℝ),
                s ∈ Set.Icc (c - L / 40) (c + L / 40) →
                Q.cO (q, s) ∈ N.carrier ∧
                (N.dD (Q.cO (q, s))).2 ∈
                  Set.Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧
                0 < N.scale * mvfderiv (𝓡 3)
                  (fun x => (N.dD x).2) (Q.cO (q, s))
                  (Q.aMA (Q.cO (q, s)))) ∧
              (∀ (q : aZ) (s : ℝ),
                s ∈ Set.Icc (c - 13 * L / 50) (c - 6 * L / 25) →
                Q.cO (q, s) ∈ Rh.carrier ∧
                (Rh.dD (Q.cO (q, s))).2 ∈
                  Set.Ioo (-(L / 5)) (19 * L / 20) ∧
                0 < Rh.scale * mvfderiv (𝓡 3)
                  (fun x => (Rh.dD x).2) (Q.cO (q, s))
                  (Q.aMA (Q.cO (q, s)))) ∧
              (∀ i ∈ C.shape.active, -L < lo i ∧ lo i ≤ -L / 2) ∧
              lo a = -(19 * L / 20) ∧
              -L < rlo ∧ rlo ≤ rhi ∧ rhi < L ∧
              V =
                ((⋃ i ∈ C.shape.active,
                  (C.b9 i).cO ''
                    (Set.univ ×ˢ Set.Icc (lo i) (3 * L / 4))) ∪
                  R.cO '' (Set.univ ×ˢ Set.Icc rlo rhi)) ∪
                  Q.cO ''
                    (Set.univ ×ˢ Set.Icc (-(19 * L / 20)) (19 * L / 20)) ∧
              IsCompact V ∧ V = connectedComponent P.center ∧ H.X ⊆ V := by
  obtain ⟨ej, hjp, gfO, hj⟩ :=
    aaz.gfP.{u}
  obtain ⟨ek, hkp, _, hk⟩ := aaz.kwo.{u}
  obtain ⟨eg, hgp, _, hg⟩ := d9.gxT.{u}
  obtain ⟨el, hlp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ev, hvp, _, d04⟩ := d9.i5l.{u}
  obtain ⟨ep, hpp, _, cxx⟩ := d9.gfQ.{u}
  obtain ⟨es, hsp, _, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨eo, hop, _, aAg⟩ :=
    d9.e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  obtain ⟨et, htp, _, graph⟩ := d9.dRi.{u}
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  refine ⟨min ej (min ek (min eg (min el (min ev (min ep (min es
    (min eo (min et (min (1 / 10000) (1 / (10000 * (B0 + Real.pi + 1)))))))))))),
    by positivity, (min_le_left _ _).trans gfO, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon C a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  rcases le_min_iff.mp hepsilon with ⟨hej, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hek, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heg, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hel, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hev, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hep, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hes, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heo, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨het, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨aZV, c6k⟩
  let L := H.epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let height (A : d9 g) (x : M) := (A.dD x).2
  let cross (A D : d9 g) (x : M) := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let slab (A : d9 g) (c d : ℝ) := A.cO '' (univ ×ˢ Icc c d)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  dsimp only
  intro R heR hy hout aqe P hP hz
  let z := P.center
  let v := height N z
  let c := -(17 * L / 20) - v
  have hzN : z ∈ N.carrier := hz.2.1
  have hv : -L < v ∧ v < -(4 * L / 5) := hz.2.2
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = H.epsilon := C.aaX a ha
  have heB : B.epsilon = H.epsilon := C.aaX b hb
  have heP := H.aR8 P hP
  have hNU : N.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have small (A : d9 g) (heA : A.epsilon = H.epsilon)
      {e : ℝ} (h : H.epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact h
  have dom (A : d9 g) (heA : A.epsilon = H.epsilon)
      {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-L) L) : (q, s) ∈ A.acG :=
    ⟨mem_univ _, by simpa only [heA] using hs⟩
  have interval (A : d9 g) (heA : A.epsilon = H.epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have coord (A : d9 g) (heA : A.epsilon = H.epsilon)
      {x : M} (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [heA] using (A.aa3 x hx).2
  have b8m (A : d9 g) {x : M} (hx : x ∈ A.carrier)
      {l r : ℝ} (hs : height A x ∈ Icc l r) : x ∈ slab A l r :=
    ⟨A.dD x, ⟨mem_univ _, hs⟩, A.an7 hx⟩
  have d05 (A : d9 g) (heA : A.epsilon = H.epsilon)
      {l r : ℝ} (hl : -L < l) (hr : r < L) : slab A l r ⊆ A.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact A.acj (dom A heA ⟨hl.trans_le hz.2.1, hz.2.2.trans_lt hr⟩)
  have kwp (A : d9 g) (heA : A.epsilon = H.epsilon)
      {l r : ℝ} (hl : -L < l) (hr : r < L) : IsCompact (slab A l r) :=
    A.kwq l r (by simpa only [heA] using hl)
      (by simpa only [heA] using hr)
  have aed : (B0 + Real.pi + 1) * H.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (by positivity : 0 < 10000 * (B0 + Real.pi + 1))).mp c6k
    nlinarith only [h]
  have bvc : B0 ≤ L / 10000 ∧ Real.pi ≤ L / 10000 := by
    have h := (le_div_iff₀ H.epsilon_pos).mpr aed
    have heq : (1 / 10000 : ℝ) / H.epsilon = L / 10000 := by dsimp only [L]; ring
    rw [heq] at h
    constructor <;> linarith only [h, hB0, Real.pi_pos]
  have cNh (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := aAg A D (small A heA heo) (small D heD heo)
      {A.dD x} isPreconnected_singleton (by
        intro z hz
        rw [mem_singleton_iff.mp hz]
        exact ⟨A.aa3 x hxA, by
          change A.cO (A.dD x) ∈ D.carrier
          rwa [A.an7 hxA]⟩)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [(abs_lt.mp hh).2]⟩
  have reciprocal (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) {x : M} (hxA : x ∈ A.carrier)
      (hxD : x ∈ D.carrier) (hp : 0 < cross A D x) : 0 < cross D A x :=
    (cxx A A D (small A heA hep) (small A heA hep) (small D heD hep)
      x hxA hxA hxD (by simpa only [cross, A.ePq hxA]
        using (zero_lt_one : (0 : ℝ) < 1)) hp).2
  have c6l (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (p : aZ) (s : ℝ)
      (hs : s ∈ Ioo (-L) L) (hx : A.cO (p, s) ∈ D.carrier)
      (hh : |height D (A.cO (p, s))| ≤ (99 / 100 : ℝ) * L)
      (hp : 0 < cross A D (A.cO (p, s))) :
      ∀ q, A.cO (q, s) ∈ D.carrier ∧
        |height D (A.cO (q, s)) - height D (A.cO (p, s))| ≤
          Real.pi ∧ 0 < cross A D (A.cO (q, s)) := by
    obtain ⟨hm, ho, sigma, oO, hc⟩ := d04 A D (small A heA hev)
      (heD.trans heA.symm) p s (interval A heA hs) hx (by simpa only [heD] using hh)
    have hsig : sigma = 1 := by
      rcases oO with rfl | rfl
      · rfl
      · have hh := (hc p).2
        change 0 < (-1 : ℝ) * cross A D (A.cO (p, s)) at hh
        norm_num only [neg_one_mul] at hh
        linarith only [hp, hh]
    subst sigma
    exact fun q => ⟨hm q, ho p q, by simpa only [one_mul] using (hc q).2⟩
  let line (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) := cNg A D (small A heA hel) (heD.trans heA.symm)
  have walk (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (q : aZ) (s t l r : ℝ)
      (hs : s ∈ Ioo (-L) L) (ht : t ∈ Ioo (-L) L)
      (hx : A.cO (q, s) ∈ D.carrier)
      (hp : 0 < cross A D (A.cO (q, s))) (hl : -L < l) (hr : r < L)
      (h0 : height D (A.cO (q, s)) ∈ Icc l r)
      (h1 : l ≤ height D (A.cO (q, s)) + (t - s) -
          (1 / 100 : ℝ) * |t - s| ∧
        height D (A.cO (q, s)) + (t - s) +
          (1 / 100 : ℝ) * |t - s| ≤ r) :
      A.cO (q, t) ∈ D.carrier ∧
        height D (A.cO (q, t)) ∈ Icc l r ∧
        |height D (A.cO (q, t)) - height D (A.cO (q, s)) -
          (t - s)| ≤ (1 / 100 : ℝ) * |t - s| ∧
        0 < cross A D (A.cO (q, t)) := by
    have hh := line A D heA heD q s t 1 l r (interval A heA hs) (interval A heA ht)
      (Or.inl rfl) hx (by simpa only [one_mul] using hp)
      (by simpa only [heD] using hl) (by simpa only [heD] using hr) (by
        intro v hv
        simp only [one_mul]
        rcases le_total s t with hst | hts
        · rw [uIcc_of_le hst] at hv
          rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1
          rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
          constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, hv.1, hv.2]
        · rw [uIcc_of_ge hts] at hv
          rw [abs_of_nonpos (sub_nonpos.mpr hts)] at h1
          rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
          constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, hv.1, hv.2])
    simpa only [one_mul] using hh t right_mem_uIcc
  obtain ⟨Rh, f, hRh, hfs, avs, hf0, hg0⟩ := hg B R (small B heB heg)
    (heR.trans heB.symm) (by simpa only [heB] using hy) (fun hx => hout (hBU hx))
  have amY : Rh.epsilon = H.epsilon := by rcases hRh with rfl | rfl <;> exact heR
  have gfR : Rh.carrier = R.carrier := by rcases hRh with rfl | rfl <;> rfl
  have c6m : Rh.center = R.center := by rcases hRh with rfl | rfl <;> rfl
  have hf (q) : -(3 * L / 10) < f q ∧ f q < -(L / 5) := by
    simpa only [heB] using hf0 q
  have nnj : range (fun q => B.cO (q, 3 * L / 4)) =
      range (fun q => Rh.cO (q, f q)) := by simpa only [heB] using hg0
  have hJ := hj C hej a b hshape Rh amY (by rwa [c6m]) (by rwa [c6m]) f hf nnj
  change (∀ q, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧
    (∀ q s, -L < s → s ≤ -(L / 20) →
      Rh.cO (q, s) ∈ U ∧ -(L / 5) < F (Rh.cO (q, s))) at hJ
  have e57 (q) : 7 * L / 10 < F (Rh.cO (q, f q)) := by
    obtain ⟨p, hp⟩ := nnj.symm ▸ mem_range_self (f := fun q => Rh.cO (q, f q)) q
    rw [← hp]; exact hJ.1 p
  obtain ⟨w, hwR, hwN, hu0, hu1⟩ := Set.not_disjoint_iff.mp
    (aqe (-(999 * L / 1000)) ⟨by linarith only [hL], by linarith only [hL]⟩)
  change w ∈ N.carrier at hwN
  have bNR : w ∈ Rh.carrier := gfR.symm ▸ hwR
  let u := height N w
  let r0 := height Rh w
  let qr := (Rh.dD w).1
  change -L < u at hu0
  change u < -(999 * L / 1000) at hu1
  have hRw : Rh.cO (qr, r0) = w := Rh.an7 bNR
  have hr0 : -(L / 20) < r0 ∧ r0 < L := by
    refine ⟨?_, (coord Rh amY bNR).2⟩
    by_contra h
    have hh := (hJ.2 qr r0 (coord Rh amY bNR).1 (le_of_not_gt h)).2
    rw [hRw] at hh; simp only [F, if_pos hwN] at hh
    linarith only [hh, hu1, hL]
  have gfS : 0 < cross Rh N w := by
    obtain ⟨sigma, oO, hs⟩ := cNh Rh N amY heN w bNR hwN
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hs
    · have w8 := line Rh N amY heN qr r0 (f qr) (-1) u (8 * L / 25)
        (interval Rh amY (coord Rh amY bNR)) (avs qr) (Or.inr rfl)
        (by rwa [hRw]) (by change 0 < -1 * cross Rh N _; rwa [hRw])
        (by simpa only [heN] using hu0) (by rw [heN]; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge (by linarith only [(hf qr).2, hr0.1, hL] : f qr ≤ r0)] at ht
          rw [hRw, abs_of_nonpos (sub_nonpos.mpr ht.2)]
          constructor <;> linarith only [(hf qr).1, hr0.2, ht.1, ht.2, hu1, hL])
      have j6 := w8 (f qr) right_mem_uIcc
      have hh := e57 qr; simp only [F, if_pos j6.1] at hh
      linarith only [hh, j6.2.1.2, hL]
  have hzP : z ∈ P.carrier := P.abQ P.aay
  obtain ⟨sigma, oO, hsig⟩ := cNh N P heN heP z hzN hzP
  obtain ⟨Q, hQP, heQ, hQc, fzE⟩ : ∃ Q : d9 g,
      (Q = P ∨ Q = P.reverse) ∧ Q.epsilon = H.epsilon ∧ Q.center = z ∧
        0 < cross N Q z := by
    rcases oO with rfl | rfl
    · exact ⟨P, Or.inl rfl, heP, rfl, by simpa only [one_mul] using hsig⟩
    · refine ⟨P.reverse, Or.inr rfl, heP, rfl, ?_⟩
      change 0 < P.scale * mvfderiv (𝓡 3) (fun y => -(P.dD y).2) z _
      rw [mvfderiv_fun_neg]
      simpa only [neg_apply, mul_neg, neg_one_mul, cross] using hsig
  have hzQ : z ∈ Q.carrier := hQc ▸ Q.abQ Q.aay
  have hQzero : height Q z = 0 := by
    rw [← hQc]; exact ((Q.aDr _).mp Q.aay).2
  let qz := (N.dD z).1
  have hNz : N.cO (qz, v) = z := N.an7 hzN
  have aiz (t : ℝ) (ht : t ∈ Ioo (-L) (-(2 * L / 5))) (q : aZ) :
      N.cO (q, t) ∈ Q.carrier ∧ 0 < cross N Q (N.cO (q, t)) ∧
        |height Q (N.cO (q, t)) - (t - v)| ≤
          (1 / 100 : ℝ) * |t - v| + Real.pi := by
    have htL : t ∈ Ioo (-L) L := ⟨ht.1, by linarith only [ht.2, hL]⟩
    have hh := walk N Q heN heQ qz v t (-(21 * L / 100)) (61 * L / 100)
      (coord N heN hzN) htL (by rwa [hNz]) (by rwa [hNz])
      (by linarith only [hL]) (by linarith only [hL])
      (by rw [hNz, hQzero]; constructor <;> linarith only [hL]) (by
        rw [hNz, hQzero]
        rcases le_total v t with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          constructor <;> linarith only [hv.1, hv.2, ht.1, ht.2, h, hL]
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          constructor <;> linarith only [hv.1, hv.2, ht.1, ht.2, h, hL])
    have hs := c6l N Q heN heQ qz t htL hh.1
      (by apply abs_le.mpr; constructor <;> linarith only [hh.2.1.1, hh.2.1.2, hL]) hh.2.2.2 q
    have he := hh.2.2.1; rw [hNz, hQzero, sub_zero] at he
    refine ⟨hs.1, hs.2.2, ?_⟩
    simpa only [add_comm] using (abs_sub_le _ _ _).trans (add_le_add hs.2.1 he)
  have cXm := aiz u ⟨hu0, by linarith only [hu1, hL]⟩ (N.dD w).1
  rw [N.an7 hwN] at cXm
  have hwQ := cXm.1
  let t0 := height Q w
  let qw := (Q.dD w).1
  have hQw : Q.cO (qw, t0) = w := Q.an7 hwQ
  have he : |t0 - (u - v)| ≤ 21 * L / 10000 := by
    have hdelta : |u - v| ≤ L / 5 :=
      abs_le.mpr ⟨by linarith only [hu0, hv.2], by linarith only [hu1, hv.1, hL]⟩
    linarith only [cXm.2.2, hdelta, bvc.2]
  have ht0 : -(203 * L / 1000) < t0 ∧ t0 < L / 500 := by
    constructor
    · linarith only [(abs_le.mp he).1, hu0, hv.2, hL]
    · have hh := (abs_le.mp cXm.2.2).2
      rcases le_total v u with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
        linarith only [hh, hu1, hv.1, bvc.2, hL]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
        linarith only [hh, h, bvc.2, hL]
  have hc : -(L / 20) < c ∧ c < 3 * L / 20 := by
    dsimp only [c]; constructor <;> linarith only [hv.1, hv.2]
  have hd : 1469 * L / 10000 < c - t0 ∧ c - t0 < 1521 * L / 10000 := by
    dsimp only [c]; constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2, hu0, hu1]
  have signs := cxx Rh N Q (small Rh amY hep) (small N heN hep)
    (small Q heQ hep) w bNR hwN hwQ gfS cXm.2.1
  have hQN := reciprocal N Q heN heQ hwN hwQ cXm.2.1
  have up := walk Q N heQ heN qw t0 c u (-(21 * L / 25))
    (coord Q heQ hwQ) ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩
    (by rwa [hQw]) (by rwa [hQw]) hu0 (by linarith only [hL])
    (by rw [hQw]; exact ⟨le_rfl, by linarith only [hu1, hL]⟩) (by
      rw [hQw, abs_of_pos (by linarith only [hd.1, hL] : 0 < c - t0)]
      constructor <;> linarith only [hd.1, hd.2, hu1, hL])
  have hn0 : -(171 * L / 200) < height N (Q.cO (qw, c)) ∧
      height N (Q.cO (qw, c)) < -(169 * L / 200) := by
    have hh := up.2.2.1
    rw [hQw, abs_of_pos (by linarith only [hd.1, hL] : 0 < c - t0)] at hh
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, hd.1, hd.2, hu0, hu1]
  have kwr := c6l Q N heQ heN qw c
    ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩ up.1
    (by apply abs_le.mpr; constructor <;> linarith only [hn0.1, hn0.2, hL]) up.2.2.2
  have hNb (q) : -(43 * L / 50) < height N (Q.cO (q, c)) ∧
      height N (Q.cO (q, c)) < -(21 * L / 25) := by
    have hh := abs_le.mp (kwr q).2.1
    constructor <;> linarith only [hh.1, hh.2, hn0.1, hn0.2, bvc.2, hL]
  let cR := c - L / 4
  have hcR : -(3 * L / 10) < cR ∧ cR < -(L / 10) := by
    dsimp only [cR]; constructor <;> linarith only [hc.1, hc.2]
  have hdt : -(1031 * L / 10000) < cR - t0 ∧ cR - t0 < -(979 * L / 10000) := by
    dsimp only [cR]; constructor <;> linarith only [hd.1, hd.2]
  have down := walk Q Rh heQ amY qw t0 cR (-(4 * L / 25)) r0
    (coord Q heQ hwQ) ⟨by linarith only [hcR.1, hL], by linarith only [hcR.2, hL]⟩
    (by rwa [hQw]) (by rw [hQw]; exact signs.2) (by linarith only [hL]) hr0.2
    (by rw [hQw]; exact ⟨by linarith only [hr0.1, hL], le_rfl⟩) (by
      rw [hQw, abs_of_neg (by linarith only [hdt.2, hL] : cR - t0 < 0)]
      constructor <;> linarith only [hdt.1, hdt.2, hr0.1, hL])
  have hde := down.2.2.1
  rw [hQw, abs_of_neg (by linarith only [hdt.2, hL] : cR - t0 < 0)] at hde
  have ddM := c6l Q Rh heQ amY qw cR
    ⟨by linarith only [hcR.1, hL], by linarith only [hcR.2, hL]⟩ down.1
    (by apply abs_le.mpr; constructor <;>
      linarith only [(abs_le.mp hde).1, (abs_le.mp hde).2, hdt.1, hdt.2, hr0.1, hr0.2, hL])
    down.2.2.2
  have g0P (q) : r0 - 104231 * L / 1000000 < height Rh (Q.cO (q, cR)) ∧
      height Rh (Q.cO (q, cR)) < r0 - 96821 * L / 1000000 := by
    have hh := abs_le.mp (ddM q).2.1
    constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hde).1,
      (abs_le.mp hde).2, hdt.1, hdt.2, bvc.2]
  have hRb (q) : -(4 * L / 25) < height Rh (Q.cO (q, cR)) ∧
      height Rh (Q.cO (q, cR)) < 91 * L / 100 := by
    constructor <;> linarith only [(g0P q).1, (g0P q).2, hr0.1, hr0.2, hL]
  have cjJ (q) (s : ℝ) (hs : s ∈ Icc (c - L / 40) (c + L / 40)) :
      Q.cO (q, s) ∈ N.carrier ∧ height N (Q.cO (q, s)) ∈
        Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧ 0 < cross Q N (Q.cO (q, s)) := by
    have habs : |s - c| ≤ L / 40 :=
      abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hh := walk Q N heQ heN q c s (-(89 * L / 100)) (-(81 * L / 100))
      ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩
      ⟨by linarith only [hc.1, hs.1, hL], by linarith only [hc.2, hs.2, hL]⟩
      (kwr q).1 (kwr q).2.2 (by linarith only [hL]) (by linarith only [hL])
      (by constructor <;> linarith only [(hNb q).1, (hNb q).2, hL])
      (by constructor <;> linarith only [(hNb q).1, (hNb q).2, hs.1, hs.2, habs, hL])
    exact ⟨hh.1, ⟨by linarith only [hh.2.1.1, hL],
      by linarith only [hh.2.1.2, hL]⟩, hh.2.2.2⟩
  have cjK (q) (s : ℝ) (hs : s ∈ Icc (c - 13 * L / 50) (c - 6 * L / 25)) :
      Q.cO (q, s) ∈ Rh.carrier ∧ height Rh (Q.cO (q, s)) ∈
        Ioo (-(L / 5)) (19 * L / 20) ∧ 0 < cross Q Rh (Q.cO (q, s)) := by
    have habs : |s - cR| ≤ L / 100 := by
      dsimp only [cR]; exact abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hh := walk Q Rh heQ amY q cR s (-(9 * L / 50)) (93 * L / 100)
      ⟨by linarith only [hcR.1, hL], by linarith only [hcR.2, hL]⟩
      ⟨by linarith only [hc.1, hs.1, hL], by linarith only [hc.2, hs.2, hL]⟩
      (ddM q).1 (ddM q).2.2 (by linarith only [hL]) (by linarith only [hL])
      (by constructor <;> linarith only [(hRb q).1, (hRb q).2, hL]) (by
        have hh := abs_le.mp habs
        constructor <;> linarith only [(hRb q).1, (hRb q).2, hh.1, hh.2, habs, hL])
    exact ⟨hh.1, ⟨by linarith only [hh.2.1.1, hL],
      by linarith only [hh.2.1.2, hL]⟩, hh.2.2.2⟩
  have rO6 (D : d9 g) (heD : D.epsilon = H.epsilon) (s l r : ℝ)
      (hs : s ∈ Ioo (-L) L) (hm : ∀ q, Q.cO (q, s) ∈ D.carrier)
      (hb : ∀ q, height D (Q.cO (q, s)) ∈ Ioo l r) :
      ∃ h : aZ → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
        (∀ q, h q ∈ Ioo l r) ∧ range (fun q => D.cO (q, h q)) =
          range (fun q => Q.cO (q, s)) := by
    obtain ⟨h, hh, hdom, hg⟩ :=
      (graph D Q (small D heD het) (small Q heQ het) s (interval Q heQ hs) hm).1
    refine ⟨h, hh, ?_, hg⟩
    intro q
    obtain ⟨p, hp⟩ := hg ▸ mem_range_self (f := fun q => D.cO (q, h q)) q
    change Q.cO (p, s) = D.cO (q, h q) at hp
    have hbq := hb p; rw [hp] at hbq
    change (D.dD (D.cO (q, h q))).2 ∈ Ioo l r at hbq
    rwa [D.aon (q, h q) (hdom q)] at hbq
  obtain ⟨hN, hhN, bhN, ghN⟩ := rO6 N heN c (-(9 * L / 10)) (-(4 * L / 5))
    ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩ (fun q => (kwr q).1)
    (fun q => ⟨by linarith only [(hNb q).1, hL], by linarith only [(hNb q).2, hL]⟩)
  obtain ⟨hR, hhR, bhR, ghR⟩ := rO6 Rh amY cR (-(L / 5)) (19 * L / 20)
    ⟨by linarith only [hcR.1, hL], by linarith only [hcR.2, hL]⟩ (fun q => (ddM q).1)
    (fun q => ⟨by linarith only [(hRb q).1, hL], by linarith only [(hRb q).2, hL]⟩)
  obtain ⟨l, hl, hla, _, hcover⟩ := hk C hek a b hshape
  let K0 : Set M := ⋃ i ∈ C.shape.active, slab (C.b9 i) (l i) (3 * L / 4)
  change U = (K0 ∪ N.region (-L) (l a)) ∪ B.region (3 * L / 4) L at hcover
  rw [hla] at hcover
  let lo : ℤ → ℝ := fun i => if i = a then -(19 * L / 20) else l i
  let K : Set M := ⋃ i ∈ C.shape.active, slab (C.b9 i) (lo i) (3 * L / 4)
  have hlo (i) (hi : i ∈ C.shape.active) : -L < lo i ∧ lo i ≤ -L / 2 := by
    by_cases h : i = a
    · simp only [lo, if_pos h]; constructor <;> linarith only [hL]
    · simpa only [lo, if_neg h] using hl i hi
  have c6n : lo a = -(19 * L / 20) := by simp only [lo, if_pos rfl]
  have b9V : K0 ⊆ K := by
    intro x hx; obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨i, hi, z, ⟨hz.1, ?_, hz.2.2⟩, rfl⟩
    by_cases h : i = a
    · subst i; rw [c6n]; rw [hla] at hz; linarith only [hz.2.1, hL]
    · simpa only [lo, if_neg h] using hz.2.1
  have hNK : slab N (-(19 * L / 20)) (3 * L / 4) ⊆ K := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨a, ha, by simpa only [c6n] using hx⟩
  have hKsub : K ⊆ U := by
    intro x hx; obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi, d05 _ (C.aaX i hi) (hlo i hi).1
      (by linarith only [hL]) hxi⟩
  have hKcompact : IsCompact K := by
    have hfinite : C.shape.active.Finite := by rw [hshape]; exact Set.finite_Icc a b
    exact hfinite.isCompact_biUnion fun i hi =>
      kwp _ (C.aaX i hi) (hlo i hi).1 (by linarith only [hL])
  have hcenter := (Rh.aDr Rh.center).mp Rh.aay
  have hyB : Rh.center ∈ closure (B.region 0 B.epsilon⁻¹) := by
    simpa only [c6m, heB] using hy
  have nnk : Rh.center ∉ B.carrier := by rw [c6m]; exact fun hx => hout (hBU hx)
  have hinter : (Rh.carrier ∩ B.carrier).Nonempty := by
    obtain ⟨x, b3W, hxB⟩ := mem_closure_iff.mp hyB Rh.carrier Rh.rO hcenter.1
    exact ⟨x, b3W, hxB.1⟩
  have hratio := (jg Rh B (small Rh amY hes) (small B heB hes) hinter).2
  have nnl : B.scale ≤ (1001 / 1000 : ℝ) * Rh.scale := by
    apply (div_le_iff₀ Rh.iO).mp; linarith only [(abs_lt.mp hratio).2]
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - H.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [aZV])
  have cZW : Real.sqrt (1 + H.epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [aZV]⟩
  have hcoef : B.scale * Real.sqrt (1 + H.epsilon) ≤
      (101 / 100 : ℝ) * (Rh.scale * Real.sqrt (1 - H.epsilon)) := by
    have hmul := mul_le_mul nnl cZW (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1001 / 1000) Rh.iO.le)
    nlinarith only [hmul, mul_le_mul_of_nonneg_left csM Rh.iO.le, Rh.iO]
  have hlast (x : M) (hx : x ∈ B.region (3 * L / 4) L) :
      x ∈ Rh.carrier ∧ |height Rh x| < 27 * L / 100 := by
    let T := L - height B x + B0
    have hT : 0 < T := by dsimp only [T]; linarith only [hB0, hx.2.2]
    have hbT : (101 / 100 : ℝ) * T < 27 * L / 100 := by
      dsimp only [T]; linarith only [hL, hx.2.1, bvc.1]
    have hu : g.edist x Rh.center ≤
        ENNReal.ofReal (B.scale * Real.sqrt (1 + H.epsilon) * T) := by
      simpa only [heB, L, T, height, B0] using B.dRq hx.1 hyB nnk
    have hd := Rh.ctK x Rh.center
    have hdc : Rh.aDE Rh.center = L := by
      simp only [d9.aDE, if_pos hcenter.1, hcenter.2,
        abs_zero, sub_zero, amY, L]
    rw [amY, hdc] at hd
    have hr := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg B.iO.le (Real.sqrt_nonneg _)) hT.le)).mp (hd.trans hu)
    have hp : 0 < Rh.scale * Real.sqrt (1 - H.epsilon) :=
      mul_pos Rh.iO (by linarith only [csM])
    have hb : |Rh.aDE x - L| ≤ (101 / 100 : ℝ) * T := by
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [hr, mul_le_mul_of_nonneg_right hcoef hT.le]
    have hm : x ∈ Rh.carrier := by
      by_contra h
      simp only [d9.aDE, if_neg h, zero_sub, abs_neg, abs_of_pos hL] at hb
      linarith only [hb, hbT, hL]
    refine ⟨hm, ?_⟩
    have hh : Rh.aDE x - L = -|height Rh x| := by
      simp only [d9.aDE, if_pos hm, amY]; change L - _ - L = _; ring
    rw [hh, abs_neg, abs_abs] at hb
    exact hb.trans_lt hbT
  have kws : Rh.region (-L) (-L / 2) ⊆ K := by
    intro x hx
    have hh := hJ.2 (Rh.dD x).1 (height Rh x) hx.2.1
      (by linarith only [hL, hx.2.2])
    rw [Rh.an7 hx.1, hcover] at hh
    rcases hh.1 with (hxK | hxN) | hxB
    · exact b9V hxK
    · have hb := hh.2; simp only [F, if_pos hxN.1] at hb
      linarith only [hL, hb, hxN.2.2]
    · linarith only [hL, (abs_lt.mp (hlast x hxB).2).1, hx.2.2]
  have retained : ∃ m : ℝ, 19 * L / 20 ≤ m ∧ m < L ∧
      (U ∪ Rh.carrier) ∪ Q.carrier =
        (K ∪ slab Rh (-(24 * L / 25)) m) ∪ slab Q (-(19 * L / 20)) (19 * L / 20) := by
    by_cases aBW : r0 ≤ 2 * L / 5
    · have hNw : N.cO ((N.dD w).1, u) = w :=
        N.an7 hwN
      have nnm := c6l N Rh heN amY (N.dD w).1 u
        (coord N heN hwN) (by rwa [hNw])
        (by rw [hNw]; apply abs_le.mpr; constructor <;> linarith only [hr0.1, aBW, hL])
        (by rw [hNw]; exact reciprocal Rh N amY heN bNR hwN gfS)
      have bN (q) : -(501 * L / 10000) < height Rh (N.cO (q, u)) ∧
          height Rh (N.cO (q, u)) ≤ 4001 * L / 10000 := by
        have hh := (nnm q).2.1; rw [hNw] at hh
        constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
          hr0.1, aBW, bvc.2]
      have cIU : N.region (-L) (-L / 2) ⊆ slab Rh (-(24 * L / 25)) (19 * L / 20) := by
        intro x hx; let s := height N x
        have hh := walk N Rh heN amY (N.dD x).1 u s
          (-(3 * L / 50)) (91 * L / 100) (coord N heN hwN) (coord N heN hx.1)
          (nnm _).1 (nnm _).2.2 (by linarith only [hL]) (by linarith only [hL])
          (by constructor <;> linarith only [(bN (N.dD x).1).1,
            (bN (N.dD x).1).2, hL]) (by
            rcases le_total u s with h | h
            · rw [abs_of_nonneg (sub_nonneg.mpr h)]
              constructor <;> linarith only [(bN (N.dD x).1).1,
                (bN (N.dD x).1).2, hx.2.1, hx.2.2, hu0, hu1, h, hL]
            · rw [abs_of_nonpos (sub_nonpos.mpr h)]
              constructor <;> linarith only [(bN (N.dD x).1).1,
                (bN (N.dD x).1).2, hx.2.1, hx.2.2, hu0, hu1, h, hL])
        rw [N.an7 hx.1] at hh; exact b8m Rh hh.1
          ⟨by linarith only [hh.2.1.1, hL], by linarith only [hh.2.1.2, hL]⟩
      have half := walk Rh N amY heN qr r0 (L / 2) u (-(11 * L / 25))
        (coord Rh amY bNR) ⟨by linarith only [hL], by linarith only [hL]⟩
        (by rwa [hRw]) (by rwa [hRw]) hu0 (by linarith only [hL])
        (by rw [hRw]; exact ⟨le_rfl, by linarith only [hu1, hL]⟩) (by
          rw [hRw, abs_of_pos (by linarith only [aBW, hL] : 0 < L / 2 - r0)]
          constructor <;> linarith only [aBW, hr0.1, hu1, hL])
      have kF := half.2.2.1
      rw [hRw, abs_of_pos (by linarith only [aBW, hL] : 0 < L / 2 - r0)] at kF
      have gfT := c6l Rh N amY heN qr (L / 2)
        ⟨by linarith only [hL], by linarith only [hL]⟩ half.1
        (by apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp kF).1,
          (abs_le.mp kF).2, aBW, hr0.1, hu0, hu1, hL]) half.2.2.2
      have bR (q) : -(91 * L / 100) < height N (Rh.cO (q, L / 2)) ∧
          height N (Rh.cO (q, L / 2)) < -(11 * L / 25) := by
        have hh := abs_le.mp (gfT q).2.1
        constructor <;> linarith only [hh.1, hh.2, (abs_le.mp kF).1,
          (abs_le.mp kF).2, aBW, hr0.1, hu0, hu1, bvc.2, hL]
      have aja : Rh.region (L / 2) L ⊆ K := by
        intro x hx; let s := height Rh x
        have hh := walk Rh N amY heN (Rh.dD x).1 (L / 2) s
          (-(23 * L / 25)) (7 * L / 100)
          ⟨by linarith only [hL], by linarith only [hL]⟩ (coord Rh amY hx.1)
          (gfT _).1 (gfT _).2.2 (by linarith only [hL]) (by linarith only [hL])
          (by constructor <;> linarith only [(bR (Rh.dD x).1).1,
            (bR (Rh.dD x).1).2, hL]) (by
            rw [abs_of_pos (sub_pos.mpr hx.2.1)]
            constructor <;> linarith only [(bR (Rh.dD x).1).1,
              (bR (Rh.dD x).1).2, hx.2.1, hx.2.2, hL])
        rw [Rh.an7 hx.1] at hh; exact hNK (b8m N hh.1
          ⟨by linarith only [hh.2.1.1, hL], by linarith only [hh.2.1.2, hL]⟩)
      have hUR : U ∪ Rh.carrier = K ∪ slab Rh (-(24 * L / 25)) (19 * L / 20) := by
        apply Subset.antisymm
        · rintro x (hxU | hxR)
          · rw [hcover] at hxU
            rcases hxU with (hxK | hxN) | hxB
            · exact Or.inl (b9V hxK)
            · exact Or.inr (cIU hxN)
            · have hh := hlast x hxB
              exact Or.inr (b8m Rh hh.1 ⟨by linarith only [(abs_lt.mp hh.2).1, hL],
                by linarith only [(abs_lt.mp hh.2).2, hL]⟩)
          · by_cases hl : height Rh x < -L / 2
            · exact Or.inl (kws ⟨hxR, (coord Rh amY hxR).1, hl⟩)
            · by_cases hh : height Rh x ≤ L / 2
              · exact Or.inr (b8m Rh hxR ⟨by linarith only [hl, hL],
                  by linarith only [hh, hL]⟩)
              · exact Or.inl (aja ⟨hxR, lt_of_not_ge hh, (coord Rh amY hxR).2⟩)
        · exact union_subset_union hKsub (d05 Rh amY
            (by linarith only [hL]) (by linarith only [hL]))
      have hclosed : IsClopen (U ∪ Rh.carrier) := ⟨(hUR.symm ▸ (hKcompact.union
        (kwp Rh amY (by linarith only [hL]) (by linarith only [hL])))).isClosed,
        (isOpen_iUnion fun i => isOpen_iUnion fun _ =>
          (C.b9 i).rO).union Rh.rO⟩
      have a1B := Q.aNT.isPreconnected.subset_isClopen hclosed
        ⟨z, hzQ, Or.inl (hNU hzN)⟩
      have hS : slab Q (-(19 * L / 20)) (19 * L / 20) ⊆
          K ∪ slab Rh (-(24 * L / 25)) (19 * L / 20) := by
        rw [← hUR]
        exact (d05 Q heQ (by linarith only [hL]) (by linarith only [hL])).trans a1B
      exact ⟨19 * L / 20, le_rfl, by linarith only [hL],
        (union_eq_left.mpr a1B).trans (hUR.trans (union_eq_left.mpr hS).symm)⟩
    · have aIB : 2 * L / 5 < r0 := lt_of_not_ge aBW
      let m := max (19 * L / 20) r0
      have hm : m < L := max_lt (by linarith only [hL]) hr0.2
      have ekE : 19 * L / 20 ≤ m := le_max_left _ _
      have hmr : r0 ≤ m := le_max_right _ _
      have cIU : N.region (-L) (-L / 2) ⊆ slab Q (-(19 * L / 20)) (19 * L / 20) := by
        intro x hx
        have hh := aiz (height N x) ⟨hx.2.1, by linarith only [hx.2.2, hL]⟩
          (N.dD x).1
        rw [N.an7 hx.1] at hh
        have hdelta : |height N x - v| ≤ L / 2 :=
          abs_le.mpr ⟨by linarith only [hx.2.1, hv.2, hL],
            by linarith only [hx.2.2, hv.1]⟩
        exact b8m Q hh.1 ⟨by
          linarith only [(abs_le.mp hh.2.2).1, hx.2.1, hv.2, hdelta, bvc.2, hL], by
          linarith only [(abs_le.mp hh.2.2).2, hx.2.2, hv.1, hdelta, bvc.2, hL]⟩
      have gfT := c6l Rh Q amY heQ qr r0 (coord Rh amY bNR)
        (by rwa [hRw]) (by rw [hRw]; apply abs_le.mpr; constructor <;>
          linarith only [ht0.1, ht0.2, hL])
        (by rw [hRw]; exact signs.1)
      have bR (q) : -(51 * L / 250) < height Q (Rh.cO (q, r0)) ∧
          height Q (Rh.cO (q, r0)) < 3 * L / 1000 := by
        have hh := (gfT q).2.1; rw [hRw] at hh
        constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
          ht0.1, ht0.2, bvc.2, hL]
      have aja (x : M) (hx : x ∈ Rh.carrier) (hxs : r0 < height Rh x) :
          x ∈ slab Q (-(19 * L / 20)) (19 * L / 20) := by
        have hh := walk Rh Q amY heQ (Rh.dD x).1 r0 (height Rh x)
          (-(21 * L / 100)) (31 * L / 50) (coord Rh amY bNR) (coord Rh amY hx)
          (gfT _).1 (gfT _).2.2 (by linarith only [hL]) (by linarith only [hL])
          (by constructor <;> linarith only [(bR (Rh.dD x).1).1,
            (bR (Rh.dD x).1).2, hL]) (by
            rw [abs_of_pos (sub_pos.mpr hxs)]
            constructor <;> linarith only [(bR (Rh.dD x).1).1,
              (bR (Rh.dD x).1).2, (coord Rh amY hx).2, aIB, hxs, hL])
        rw [Rh.an7 hx] at hh; exact b8m Q hh.1
          ⟨by linarith only [hh.2.1.1, hL], by linarith only [hh.2.1.2, hL]⟩
      have qp := walk Q N heQ heN qw t0 (7 * L / 10) u (11 * L / 50)
        (coord Q heQ hwQ) ⟨by linarith only [hL], by linarith only [hL]⟩
        (by rwa [hQw]) (by rwa [hQw]) hu0 (by linarith only [hL])
        (by rw [hQw]; exact ⟨le_rfl, by linarith only [hu1, hL]⟩) (by
          rw [hQw, abs_of_pos (by linarith only [ht0.2, hL] : 0 < 7 * L / 10 - t0)]
          constructor <;> linarith only [ht0.1, ht0.2, hu1, hL])
      have hqp := qp.2.2.1
      rw [hQw, abs_of_pos (by linarith only [ht0.2, hL] : 0 < 7 * L / 10 - t0)] at hqp
      have nnn := c6l Q N heQ heN qw (7 * L / 10)
        ⟨by linarith only [hL], by linarith only [hL]⟩ qp.1
        (by apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp hqp).1,
          (abs_le.mp hqp).2, hu0, hu1, ht0.1, ht0.2, hL]) qp.2.2.2
      have bQ (q) : -(31 * L / 100) < height N (Q.cO (q, 7 * L / 10)) ∧
          height N (Q.cO (q, 7 * L / 10)) < -(43 * L / 500) := by
        have hh := abs_le.mp (nnn q).2.1
        constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hqp).1,
          (abs_le.mp hqp).2, hu0, hu1, ht0.1, ht0.2, bvc.2, hL]
      have a3W : Q.region (7 * L / 10) L ⊆ K := by
        intro x hx
        have hh := walk Q N heQ heN (Q.dD x).1 (7 * L / 10) (height Q x)
          (-(8 * L / 25)) (11 * L / 50)
          ⟨by linarith only [hL], by linarith only [hL]⟩ (coord Q heQ hx.1)
          (nnn _).1 (nnn _).2.2 (by linarith only [hL]) (by linarith only [hL])
          (by constructor <;> linarith only [(bQ (Q.dD x).1).1,
            (bQ (Q.dD x).1).2, hL]) (by
            rw [abs_of_pos (sub_pos.mpr hx.2.1)]
            constructor <;> linarith only [(bQ (Q.dD x).1).1,
              (bQ (Q.dD x).1).2, hx.2.1, hx.2.2, hL])
        rw [Q.an7 hx.1] at hh; exact hNK (b8m N hh.1
          ⟨by linarith only [hh.2.1.1, hL], by linarith only [hh.2.1.2, hL]⟩)
      have bog : Q.region (-L) (-L / 2) ⊆ slab Rh (-(24 * L / 25)) m := by
        intro x hx
        have hh := walk Q Rh heQ amY (Q.dD x).1 cR (height Q x)
          (-(63 * L / 100)) (23 * L / 25)
          ⟨by linarith only [hcR.1, hL], by linarith only [hcR.2, hL]⟩ (coord Q heQ hx.1)
          (ddM _).1 (ddM _).2.2 (by linarith only [hL]) (by linarith only [hL])
          (by constructor <;> linarith only [(g0P (Q.dD x).1).1,
            (g0P (Q.dD x).1).2, aIB, hr0.2, hL]) (by
            rw [abs_of_neg (by linarith only [hx.2.2, hcR.1, hL] : height Q x - cR < 0)]
            constructor <;> linarith only [(g0P (Q.dD x).1).1,
              (g0P (Q.dD x).1).2, hx.2.1, hx.2.2, hcR.1, hcR.2,
              aIB, hr0.2, hL])
        rw [Q.an7 hx.1] at hh; exact b8m Rh hh.1
          ⟨by linarith only [hh.2.1.1, hL], by linarith only [hh.2.1.2, ekE, hL]⟩
      refine ⟨m, ekE, hm, Subset.antisymm ?_ ?_⟩
      · rintro x ((hxU | hxR) | hxQ)
        · rw [hcover] at hxU
          rcases hxU with (hxK | hxN) | hxB
          · exact Or.inl (Or.inl (b9V hxK))
          · exact Or.inr (cIU hxN)
          · have hh := hlast x hxB
            exact Or.inl (Or.inr (b8m Rh hh.1 ⟨by linarith only [(abs_lt.mp hh.2).1, hL],
              by linarith only [(abs_lt.mp hh.2).2, ekE, hL]⟩))
        · by_cases hl : height Rh x < -L / 2
          · exact Or.inl (Or.inl (kws ⟨hxR, (coord Rh amY hxR).1, hl⟩))
          · by_cases hh : height Rh x ≤ r0
            · exact Or.inl (Or.inr (b8m Rh hxR ⟨by linarith only [hl, hL], hh.trans hmr⟩))
            · exact Or.inr (aja x hxR (lt_of_not_ge hh))
        · by_cases hl : height Q x < -L / 2
          · exact Or.inl (Or.inr (bog ⟨hxQ, (coord Q heQ hxQ).1, hl⟩))
          · by_cases hh : height Q x ≤ 7 * L / 10
            · exact Or.inr (b8m Q hxQ ⟨by linarith only [hl, hL],
                by linarith only [hh, hL]⟩)
            · exact Or.inl (Or.inl (a3W ⟨hxQ, lt_of_not_ge hh, (coord Q heQ hxQ).2⟩))
      · exact union_subset_union (union_subset_union hKsub
          (d05 Rh amY (by linarith only [hL]) hm))
          (d05 Q heQ (by linarith only [hL]) (by linarith only [hL]))
  obtain ⟨m, ekE, hm, ana⟩ := retained
  obtain ⟨rlo, rhi, cIB, nno, cIC, abC⟩ : ∃ rlo rhi : ℝ,
      -L < rlo ∧ rlo ≤ rhi ∧ rhi < L ∧
        slab Rh (-(24 * L / 25)) m = slab R rlo rhi := by
    rcases hRh with h | h
    · exact ⟨-(24 * L / 25), m, by linarith only [hL],
        by linarith only [ekE, hL], hm, by rw [h]⟩
    · refine ⟨-m, 24 * L / 25, by linarith only [hm],
        by linarith only [ekE, hL], by linarith only [hL], ?_⟩
      rw [h]; apply Subset.antisymm <;> rintro x ⟨⟨q, s⟩, hs, rfl⟩
      · exact ⟨(q, -s), ⟨mem_univ _,
          by linarith only [hs.2.2], by linarith only [hs.2.1]⟩, rfl⟩
      · refine ⟨(q, -s), ⟨mem_univ _,
          by linarith only [hs.2.2], by linarith only [hs.2.1]⟩, ?_⟩
        change R.cO (q, - -s) = _; rw [neg_neg]
  rw [gfR, abC] at ana
  let V := (U ∪ R.carrier) ∪ Q.carrier
  have hVc : IsCompact V := by
    change IsCompact ((U ∪ R.carrier) ∪ Q.carrier)
    rw [ana]
    exact (hKcompact.union (kwp R heR cIB cIC)).union
      (kwp Q heQ (by linarith only [hL]) (by linarith only [hL]))
  have hVo : IsOpen V :=
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO).union
      R.rO).union Q.rO
  have hUc : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]; exact ordConnected_Icc
    · intro i _; exact (C.b9 i).aNT
    · intro i hi hn; change i + 1 ∈ C.shape.active at hn
      exact C.aX5 i hi hn
  have aNL : IsConnected V := IsConnected.union
    ⟨z, Or.inl (hNU hzN), hzQ⟩
    (IsConnected.union ⟨w, hNU hwN, hwR⟩ hUc R.aNT) Q.aNT
  have hzV : z ∈ V := Or.inl (Or.inl (hNU hzN))
  exact ⟨Q, Rh, w, f, hN, hR, lo, rlo, rhi, hQP, hRh, heQ, amY,
    ⟨⟨hwN, bNR⟩, hwQ⟩, hu1, hr0.1, he, gfS, cXm.2.1,
    hfs, hf, nnj, hhN, bhN, ghN, hhR, bhR, ghR, cjJ, cjK, hlo, c6n,
    cIB, nno, cIC, ana, hVc,
    Subset.antisymm (aNL.subset_connectedComponent hzV)
      ((show IsClopen V from ⟨hVc.isClosed, hVo⟩).connectedComponent_subset hzV),
    H.bho.isPreconnected.subset_isClopen ⟨hVc.isClosed, hVo⟩ ⟨z, hz.1, hzV⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem axp.ac7T :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (N : d9 g), N.epsilon = H.epsilon →
      N.center ∈ H.X → ¬ H.X ⊆ N.carrier →
        let L := H.epsilon⁻¹
        let A := N.region (-L) (-(4 * L / 5))
        (∃ P ∈ H.vP, P.epsilon = H.epsilon ∧
          P.center ∈ H.X ∩ A) ∨
        (Disjoint H.X A ∧
          ∃ (P Q : d9 g),
            P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
            P.epsilon = H.epsilon ∧ Q.epsilon = H.epsilon ∧
            Q.center ∈ H.X ∩ N.carrier ∧
            (N.dD Q.center).2 = 3 * L / 20 ∧
            N.carrier \ A ⊆ Q.region (-(49 * L / 50)) (49 * L / 50) ∧
            closure (Q.region (-L) (-(99 * L / 100))) ⊆
              N.region (-(9 * L / 10)) (-(4 * L / 5)) ∧
            ∀ V : Set M,
              H.X ∩ (N.carrier ∪ V) ⊆ Q.carrier ∪ V) := by
  obtain ⟨es, hsp, diu, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  obtain ⟨el, hlp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ev, hvp, _, d04⟩ := d9.i5l.{u}
  obtain ⟨ep, hpp, _, cxx⟩ := d9.gfQ.{u}
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 10000 * (B0 + Real.pi + 1) := by positivity
  refine ⟨min es (min el (min ev (min ep
    (min (1 / 10000) (1 / (10000 * (B0 + Real.pi + 1))))))),
    by positivity, (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g H oQ N heN hcenter hnot
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L : ℝ := H.epsilon⁻¹
  let A := N.region (-L) (-(4 * L / 5))
  let height (E : d9 g) (x : M) : ℝ := (E.dD x).2
  let cross (E D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (E.aMA x)
  let slab (E : d9 g) (c d : ℝ) :=
    E.cO '' (univ ×ˢ Icc c d)
  dsimp only
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  by_cases nZ : (H.X ∩ A).Nonempty
  · left
    obtain ⟨x, hxX, hxA⟩ := nZ
    obtain ⟨P, hP, hPc⟩ := H.bCK x hxX
    refine ⟨P, hP, H.aR8 P hP, ?_⟩
    rw [hPc]
    exact ⟨hxX, hxA⟩
  right
  have kO : Disjoint H.X A := Set.disjoint_left.mpr fun x hxX hxA =>
    nZ ⟨x, hxX, hxA⟩
  refine ⟨kO, ?_⟩
  rcases le_min_iff.mp oQ with ⟨hes, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hel, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hev, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hep, oQ⟩
  rcases le_min_iff.mp oQ with ⟨aZV, c6k⟩
  have small (E : d9 g) (heE : E.epsilon = H.epsilon)
      {e : ℝ} (h : H.epsilon ≤ e) : E.epsilon ≤ e := by rw [heE]; exact h
  have interval (E : d9 g) (heE : E.epsilon = H.epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
    simpa only [heE] using hs
  have coord (E : d9 g) (heE : E.epsilon = H.epsilon)
      {x : M} (hx : x ∈ E.carrier) : height E x ∈ Ioo (-L) L := by
    simpa only [heE] using (E.aa3 x hx).2
  have b8m (E : d9 g) {x : M} (hx : x ∈ E.carrier)
      {c d : ℝ} (hh : height E x ∈ Icc c d) : x ∈ slab E c d :=
    ⟨E.dD x, ⟨mem_univ _, hh⟩, E.an7 hx⟩
  have kwu (E : d9 g) (heE : E.epsilon = H.epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) :
      IsClosed (slab E c d) ∧
        ∀ x ∈ slab E c d, x ∈ E.carrier ∧ height E x ∈ Icc c d := by
    constructor
    · exact (E.aOz (by rw [heE]; exact hc)
        (by rw [heE]; exact hd)).isClosed
    · rintro x ⟨z, hz, rfl⟩
      have hzE : z ∈ E.acG :=
        ⟨mem_univ _, interval E heE ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩⟩
      refine ⟨E.acj hzE, ?_⟩
      change (E.dD (E.cO z)).2 ∈ Icc c d
      rw [E.aib hzE]
      exact hz.2
  have ac79 : ∃ y ∈ H.X ∩ N.carrier, height N y = 3 * L / 20 := by
    by_contra hnone
    let O := N.region (-(9 * L / 10)) (3 * L / 20)
    let K := slab N (-(9 * L / 10)) (3 * L / 20)
    have hK := kwu N heN (c := -(9 * L / 10)) (d := 3 * L / 20)
      (by linarith only [hL]) (by linarith only [hL])
    have hOK : O ⊆ K := fun x hx => b8m N hx.1 ⟨hx.2.1.le, hx.2.2.le⟩
    have gfU : closure O ⊆ K := closure_minimal hOK hK.1
    have kH : closure O ∩ H.X ⊆ O := by
      intro x hx
      obtain ⟨hxN, hh⟩ := hK.2 x (gfU hx.1)
      have nW : -(4 * L / 5) ≤ height N x := by
        by_contra h
        exact (Set.disjoint_left.mp kO) hx.2
          ⟨hxN, (coord N heN hxN).1, lt_of_not_ge h⟩
      have hne : height N x ≠ 3 * L / 20 := fun h => hnone ⟨x, ⟨hx.2, hxN⟩, h⟩
      refine ⟨hxN, ?_, ?_⟩
      · change -(9 * L / 10) < height N x
        linarith only [nW, hL]
      · rcases lt_or_eq_of_le hh.2 with hlt | heq
        · exact hlt
        · exact False.elim (hne heq)
    have hc := (N.aDr N.center).mp N.aay
    have hcO : N.center ∈ O := by
      refine ⟨hc.1, ?_⟩
      rw [hc.2]
      constructor <;> linarith only [hL]
    have hXO : H.X ⊆ O := H.bho.isPreconnected.subset_of_closure_inter_subset
      (N.a5F _ _) ⟨N.center, hcenter, hcO⟩ kH
    exact hnot (fun _ hx => (hXO hx).1)
  obtain ⟨y, hy, hNy⟩ := ac79
  obtain ⟨P, hP, hPc⟩ := H.bCK y hy.1
  have heP : P.epsilon = H.epsilon := H.aR8 P hP
  have hyP : y ∈ P.carrier := hPc ▸ P.abQ P.aay
  have a35 : (P.dD y).2 = 0 := by
    rw [← hPc]
    exact ((P.aDr _).mp P.aay).2
  have aed : (B0 + Real.pi + 1) * H.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ hden).mp c6k
    nlinarith only [h]
  have bvc : B0 ≤ L / 10000 ∧ Real.pi ≤ L / 10000 := by
    have h := (le_div_iff₀ H.epsilon_pos).mpr aed
    have heq : (1 / 10000 : ℝ) / H.epsilon = L / 10000 := by dsimp only [L]; ring
    rw [heq] at h
    constructor <;> linarith only [h, hB0, Real.pi_pos]
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - H.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [aZV])
  have cZW : Real.sqrt (1 + H.epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [aZV]⟩
  have evz : 0 < Real.sqrt (1 - H.epsilon) := by linarith only [csM]
  let d := P.scale * Real.sqrt (1 - H.epsilon)
  have akF : 0 < d := mul_pos P.iO evz
  have hratio := (jg P N (small P heP hes) (small N heN hes) ⟨y, hyP, hy.2⟩).2
  have ac8a : N.scale ≤ (1001 / 1000 : ℝ) * P.scale := by
    apply (div_le_iff₀ P.iO).mp
    linarith only [(abs_lt.mp hratio).2]
  have hcoeff : N.scale * Real.sqrt (1 + H.epsilon) ≤ (101 / 100 : ℝ) * d := by
    calc
      _ ≤ ((1001 / 1000 : ℝ) * P.scale) * (1001 / 1000) :=
        mul_le_mul ac8a cZW (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) P.iO.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left csM P.iO.le
        change P.scale * (999 / 1000 : ℝ) ≤ d at h
        linarith only [h, P.iO]
  have ac8b : P.aDE y = L := by
    simp only [d9.aDE, if_pos hyP, heP, a35, abs_zero, sub_zero]
    rfl
  have rPc : N.carrier \ A ⊆ P.region (-(49 * L / 50)) (49 * L / 50) := by
    intro x hx
    have beQ := coord N heN hx.1
    have nW : -(4 * L / 5) ≤ height N x := by
      by_contra h
      exact hx.2 ⟨hx.1, beQ.1, lt_of_not_ge h⟩
    have hdelta : |height N y - height N x| ≤ 19 * L / 20 := by
      rw [hNy]
      apply abs_le.mpr
      constructor <;> linarith only [nW, beQ.2, hL]
    have hdist := N.dnD hx.1 hy.2
    rw [heN] at hdist
    have j4 : N.scale * Real.sqrt (1 + H.epsilon) *
        (|height N y - height N x| + B0) ≤ d * ((959601 / 1000000 : ℝ) * L) := by
      calc
        _ ≤ ((101 / 100 : ℝ) * d) * (|height N y - height N x| + B0) :=
          mul_le_mul_of_nonneg_right hcoeff (add_nonneg (abs_nonneg _) hB0.le)
        _ ≤ ((101 / 100 : ℝ) * d) * (19 * L / 20 + B0) :=
          mul_le_mul_of_nonneg_left (add_le_add hdelta le_rfl) (by positivity)
        _ ≤ ((101 / 100 : ℝ) * d) * (19 * L / 20 + L / 10000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl bvc.1) (by positivity)
        _ = _ := by ring
    have be0 : g.edist x y < ENNReal.ofReal (d * (49 * L / 50)) := by
      apply (hdist.trans (ENNReal.ofReal_le_ofReal j4)).trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      exact mul_lt_mul_of_pos_left (by linarith only [hL]) akF
    have ahb := P.ctK x y
    rw [heP, ac8b] at ahb
    change ENNReal.ofReal (d * |P.aDE x - L|) ≤ g.edist x y at ahb
    have habs : |P.aDE x - L| < 49 * L / 50 := by
      have hh := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
        (ahb.trans_lt be0)
      exact (mul_lt_mul_iff_right₀ akF).mp hh
    have hxP : x ∈ P.carrier := by
      by_contra hout
      have hh := habs
      simp only [d9.aDE, if_neg hout, zero_sub, abs_neg,
        abs_of_pos hL] at hh
      linarith only [hh, hL]
    have zF : P.aDE x - L = -|height P x| := by
      simp only [d9.aDE, if_pos hxP, heP]
      change L - |height P x| - L = -|height P x|
      ring
    rw [zF, abs_neg, abs_abs] at habs
    exact ⟨hxP, (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩
  let qN := (N.dD y).1
  have f90 : N.cO (qN, 3 * L / 20) = y := by
    rw [← hNy]
    exact N.an7 hy.2
  obtain ⟨_, _, sigma, oO, hsig⟩ := d04 N P (small N heN hev)
    (heP.trans heN.symm) qN (3 * L / 20)
    (interval N heN ⟨by linarith only [hL], by linarith only [hL]⟩)
    (by rw [f90]; exact hyP) (by rw [f90, a35, abs_zero, heP]; positivity)
  have fIX : 0 < sigma * cross N P y := by
    have hh := (hsig qN).2
    change 0 < sigma * cross N P (N.cO (qN, 3 * L / 20)) at hh
    rw [f90] at hh
    exact hh
  obtain ⟨Q, hQP, heQ, hQc, fzE⟩ :
      ∃ Q : d9 g, (Q = P ∨ Q = P.reverse) ∧ Q.epsilon = H.epsilon ∧
        Q.center = y ∧ 0 < cross N Q y := by
    rcases oO with rfl | rfl
    · exact ⟨P, Or.inl rfl, heP, hPc, by simpa only [one_mul] using fIX⟩
    · refine ⟨P.reverse, Or.inr rfl, heP, hPc, ?_⟩
      have hneg : cross N P.reverse y = -(cross N P y) := by
        change P.scale * mvfderiv (𝓡 3) (fun x => -(P.dD x).2) y
          (N.aMA y) = _
        rw [mvfderiv_fun_neg]
        simp only [neg_apply, mul_neg, cross]
      rw [hneg]
      simpa only [neg_one_mul] using fIX
  have hyQ : y ∈ Q.carrier := hQc ▸ Q.abQ Q.aay
  have hQzero : (Q.dD y).2 = 0 := by
    rw [← hQc]
    exact ((Q.aDr _).mp Q.aay).2
  have eVg := (cxx N N Q (small N heN hep) (small N heN hep)
    (small Q heQ hep) y hy.2 hy.2 hyQ
    (by simpa only [N.ePq hy.2] using
      (zero_lt_one : (0 : ℝ) < 1)) fzE).2
  let qQ := (Q.dD y).1
  have dZD : Q.cO (qQ, 0) = y := by
    rw [← hQzero]
    exact Q.an7 hyQ
  obtain ⟨oL, aE5, rho, jD, hsign⟩ := d04 Q N (small Q heQ hev)
    (heN.trans heQ.symm) qQ 0 (interval Q heQ ⟨by linarith only [hL], hL⟩)
    (by rw [dZD]; exact hy.2) (by
      rw [dZD, heN]
      change |height N y| ≤ (99 / 100 : ℝ) * L
      rw [hNy, abs_of_pos (by positivity : 0 < 3 * L / 20)]
      linarith only [hL])
  have ac7W : rho = 1 := by
    rcases jD with rfl | rfl
    · rfl
    · have hbad := (hsign qQ).2
      rw [dZD] at hbad
      change 0 < (-1 : ℝ) * cross Q N y at hbad
      change 0 < cross Q N y at eVg
      exfalso
      linarith only [hbad, eVg]
  subst rho
  have agO (q : aZ) :
      Q.cO (q, 0) ∈ N.carrier ∧
        ((1499 / 10000 : ℝ) * L ≤ height N (Q.cO (q, 0)) ∧
          height N (Q.cO (q, 0)) ≤ (1501 / 10000 : ℝ) * L) ∧
        0 < cross Q N (Q.cO (q, 0)) := by
    refine ⟨oL q, ?_, by simpa only [one_mul, cross] using (hsign q).2⟩
    have hh := aE5 qQ q
    change |height N (Q.cO (q, 0)) -
      height N (Q.cO (qQ, 0))| ≤ Real.pi at hh
    rw [dZD, hNy] at hh
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, bvc.2]
  have rPd : N.carrier \ A ⊆ Q.region (-(49 * L / 50)) (49 * L / 50) := by
    rcases hQP with h | h
    · rw [h]
      exact rPc
    · rw [h, P.bFP]
      simpa only [neg_neg] using rPc
  let nnq := slab N (-(87 * L / 100)) (-(82 * L / 100))
  have dx0 := kwu N heN (c := -(87 * L / 100)) (d := -(82 * L / 100))
    (by linarith only [hL]) (by linarith only [hL])
  have htail : Q.region (-L) (-(99 * L / 100)) ⊆ nnq := by
    intro x hx
    let q := (Q.dD x).1
    let s := height Q x
    have hs : s ∈ Ioo (-L) (-(99 * L / 100)) := hx.2
    have hsL : s ∈ Ioo (-L) L := ⟨hs.1, by linarith only [hs.2, hL]⟩
    have hmap : Q.cO (q, s) = x := Q.an7 hx.1
    have hc := agO q
    have w8 := cNg Q N (small Q heQ hel) (heN.trans heQ.symm)
      q 0 s 1 (-(87 * L / 100)) (L / 5)
      (interval Q heQ ⟨by linarith only [hL], hL⟩) (interval Q heQ hsL)
      (Or.inl rfl) hc.1 (by simpa only [one_mul, cross] using hc.2.2)
      (by rw [heN]; change -L < -(87 * L / 100); linarith only [hL])
      (by rw [heN]; change L / 5 < L; linarith only [hL]) (by
        intro t ht
        rw [uIcc_of_ge (by linarith only [hs.2, hL] : s ≤ 0)] at ht
        rw [sub_zero, one_mul, abs_of_nonpos ht.2]
        change -(87 * L / 100) ≤ height N (Q.cO (q, 0)) +
            t - (1 / 100 : ℝ) * (-t) ∧
          height N (Q.cO (q, 0)) + t + (1 / 100 : ℝ) * (-t) ≤ L / 5
        constructor <;> linarith only [hc.2.1.1, hc.2.1.2, ht.1, ht.2, hs.1, hL])
    have j6 := w8 s right_mem_uIcc
    have ac8c : x ∈ N.carrier := by simpa only [hmap] using j6.1
    have hh := j6.2.2.1
    rw [hmap, sub_zero, one_mul,
      abs_of_neg (by linarith only [hs.2, hL] : s < 0)] at hh
    change |height N x - height N (Q.cO (q, 0)) - s| ≤
      (1 / 100 : ℝ) * (-s) at hh
    apply b8m N ac8c
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
      hc.2.1.1, hc.2.1.2, hs.1, hs.2, hL]
  have ac8d : closure (Q.region (-L) (-(99 * L / 100))) ⊆
      N.region (-(9 * L / 10)) (-(4 * L / 5)) := by
    intro x hx
    obtain ⟨hxN, hh⟩ := dx0.2 x (closure_minimal htail dx0.1 hx)
    refine ⟨hxN, ?_, ?_⟩
    · change -(9 * L / 10) < height N x
      linarith only [hh.1, hL]
    · change height N x < -(4 * L / 5)
      linarith only [hh.2, hL]
  refine ⟨P, Q, hP, hQP, heP, heQ, ?_, ?_, rPd, ac8d, ?_⟩
  · rw [hQc]
    exact hy
  · rw [hQc]
    exact hNy
  · intro V x hx
    rcases hx.2 with hxN | hxV
    · exact Or.inl ((rPd ⟨hxN, fun hxA =>
        (Set.disjoint_left.mp kO) hx.1 hxA⟩).1)
    · exact Or.inr hxV
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def dd4 : List (d9 g) → Opens M
  | [] => ⊥
  | N :: xs => N.aeb ⊔ dd4 xs
@[simp] theorem pWA : dd4 ([] : List (d9 g)) = ⊥ := rfl
@[simp] theorem l7L (N : d9 g) (xs : List (d9 g)) :
    dd4 (N :: xs) = N.aeb ⊔ dd4 xs := rfl
theorem pWz (xs : List (d9 g)) :
    (dd4 xs : Set M) = ⋃ N ∈ xs, N.carrier := by
  induction xs with
  | nil => simp
  | cons N xs ih =>
    rw [l7L]
    ext x
    simp only [Opens.coe_sup, mem_union, ih, mem_iUnion, List.mem_cons]
    aesop
theorem advq :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ ε₀) →
        ∀ b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹, b < -A.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Qc CylModel (𝓡 3) e8 U ∞)
          (T : Qc CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T p) →
        (∀ p : e8, b < (A.dD (T p)).2 ↔ 0 < p.2) →
        IsCompact K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L) →
        ∃ (N : d9 g) (c : ℝ)
          (D : Qc CylModel (𝓡 3)
            e8 ↥(U ⊔ dd4 xs) ∞)
          (T' : Qc CylModel (𝓡 3) e8 N.aeb ∞),
          N ∈ A :: xs ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
          (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  obtain ⟨ε₀, hε₀, bvP, hstep⟩ := rW8.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A xs cQ b hb hbq U L K S hAU F T cgF aX6
    hK cW hdecomp j4 r hr ad6 hchain kO
  induction xs generalizing A b U K r with
  | nil =>
    have hU : U = U ⊔ dd4 (g := g) [] := by rw [pWA, sup_bot_eq]
    have hout : ∃ (N : d9 g) (c : ℝ)
        (D : Qc CylModel (𝓡 3) e8 U ∞)
        (T' : Qc CylModel (𝓡 3) e8 N.aeb ∞),
        N ∈ [A] ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
        (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
        (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
        N = [A].getLast (by simp) ∧
        (([] : List (d9 g)) ≠ [] →
          Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :=
      ⟨A, b, F, T, by simp, hb, cgF, aX6, rfl, by simp⟩
    exact hU ▸ hout
  | cons B xs ih =>
    obtain ⟨hAB, hrest⟩ := List.isChain_cons_cons.mp hchain
    let s := -(3 / 4 : ℝ) * B.epsilon⁻¹
    have hi := inv_pos.mpr B.epsilon_pos
    have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      dsimp [s]
      constructor <;> linarith
    have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
    obtain ⟨D, T', K', r', _, hr', hK', arA, dbB, bp0, cgE,
      bMb, igX, _, _, dbC⟩ :=
      hstep A B (cQ A (by simp)) (cQ B (by simp)) hAB.1 hAB.2 b s hb hs hbq hsq
        U L K S hAU F T cgF aX6 hK cW hdecomp
        (kO B (by simp)).1 (kO B (by simp)).2 j4 r hr ad6
    obtain ⟨N, c, D', T'', hN, hc, igY, igZ, hlast, bfI⟩ :=
      ih B (fun N hN => cQ N (List.mem_cons_of_mem A hN))
      s hs hsq (U ⊔ B.aeb) K' subset_union_right D T' bMb igX
      hK' arA dbB bp0 r' hr' cgE hrest
      (fun N hN => kO N (List.mem_cons_of_mem B hN))
    rw [l7L, ← sup_assoc]
    refine ⟨N, c, D', T'', List.mem_cons_of_mem A hN, hc, igY, igZ,
      by simpa only [List.getLast_cons_cons] using hlast, ?_⟩
    intro _
    by_cases hxs : xs = []
    · subst xs
      have hNB : N = B := by simpa using hlast
      rw [hNB]
      exact dbC
    · exact (bfI hxs).mono_left subset_union_left
theorem rWT :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ ε₀) →
        ∀ a b : ℝ, a ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ → a < b → b < -A.epsilon⁻¹ / 2 →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier (A.region (-A.epsilon⁻¹) a)) →
        ∃ (D : Qc CylModel (𝓡 3)
          e8 (dd4 (A :: xs)) ∞)
          (N : d9 g) (c : ℝ), N ∈ A :: xs ∧
          c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => N.cO (q, c)) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint A.carrier (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  obtain ⟨ε₀, hε₀, bvP, bLA⟩ := advq.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A xs cQ a b ha hb hab hbq hchain kO
  let K := A.b6u (fun _ => a) (fun _ => b)
  let L := A.region (-A.epsilon⁻¹) a
  let S := range (fun q : aZ => A.cO (q, a))
  have hK : IsCompact K := A.fjT (fun _ => a) (fun _ => b)
    continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have cW : frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) :=
    A.iAw (fun _ => a) (fun _ => b)
      continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have hdecomp : A.carrier = (L ∪ K) ∪ A.region b A.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have ht := (A.aa3 x hx).2
      by_cases nW : (A.dD x).2 < a
      · exact Or.inl (Or.inl ⟨hx, ht.1, nW⟩)
      by_cases tW : b < (A.dD x).2
      · exact Or.inr ⟨hx, tW, ht.2⟩
      exact Or.inl (Or.inr ⟨hx, le_of_not_gt nW, le_of_not_gt tW⟩)
    · rintro ((hx | hx) | hx) <;> exact hx.1
  have j4 : Disjoint (A.region b A.epsilon⁻¹) K := by
    apply disjoint_left.mpr
    exact fun x hx hk => not_lt_of_ge hk.2.2 hx.2.1
  have ad6 (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
      (nW : b - (b - a) < t) (tW : t ≤ b) : A.cO (q, t) ∈ K :=
    (A.iAy (fun _ => a) (fun _ => b) ht).mpr
      ⟨by linarith, tW⟩
  obtain ⟨_, T, _, _, _, aX6⟩ := A.dRT (fun _ => b)
    contMDiff_const (fun _ => hb)
  have aIi (p : e8) : b < (A.dD (T p)).2 ↔ 0 < p.2 := by
    simpa only [not_le] using not_congr (aX6 p)
  have dmP : ∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L := by
    intro B hB
    refine ⟨((kO B hB).closure_right B.rO).mono_right ?_, kO B hB⟩
    rintro x ⟨q, rfl⟩
    have h := A.gJR (fun _ => a) (fun _ => ha) q
    have hEq : A.bUg (fun _ => a) = A.region (-A.epsilon⁻¹) a := by
      ext x
      exact ⟨fun hx => ⟨hx.1, (A.aa3 x hx.1).2.1, hx.2⟩,
        fun hx => ⟨hx.1, hx.2.2⟩⟩
    rwa [hEq] at h
  obtain ⟨N, c, D, T', hN, hc, bMb, ig0, hlast, bfI⟩ :=
    bLA A xs cQ b hb hbq A.aeb L K S subset_rfl T T
    (fun _ _ => rfl) aIi hK cW hdecomp j4 (b - a) (sub_pos.mpr hab)
      ad6 hchain dmP
  exact ⟨D, N, c, hN, hc, N.ig1 _ c hc D T' bMb ig0,
    hlast, bfI⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def bpc (N : ℕ → d9 g) : ℕ → Opens M
  | 0 => (N 0).aeb
  | n + 1 => bpc N n ⊔ (N (n + 1)).aeb
@[simp] theorem afDm (N : ℕ → d9 g) :
    bpc N 0 = (N 0).aeb := rfl
@[simp] theorem afDn (N : ℕ → d9 g) (n : ℕ) :
    bpc N (n + 1) = bpc N n ⊔ (N (n + 1)).aeb := rfl
theorem jXB (N : ℕ → d9 g) : Monotone (bpc N) :=
  monotone_nat_of_le_succ fun _ => le_sup_left
theorem l7H (N : ℕ → d9 g) (n : ℕ) :
    (N n).carrier ⊆ bpc N n := by
  cases n with
  | zero => exact subset_rfl
  | succ n => exact subset_union_right
theorem jXz (N : ℕ → d9 g) :
    (⨆ n, bpc N n) = ⨆ n, (N n).aeb := by
  apply le_antisymm
  · apply iSup_le
    intro n
    induction n with
    | zero => exact le_iSup (fun n => (N n).aeb) 0
    | succ n ih => exact sup_le ih (le_iSup (fun n => (N n).aeb) (n + 1))
  · apply iSup_le
    intro n
    exact (l7H N n).trans (le_iSup (bpc N) n)
theorem rW2 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N : ℕ → d9 g),
        (∀ n, (N n).epsilon ≤ ε₀) →
        (∀ n, (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
          (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier) →
        (∀ n, (N n).carrier ∩ (N (n + 1)).carrier ⊆
          (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
            (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
              ((N (n + 1)).epsilon⁻¹ / 2)) →
        (∀ n, Disjoint (N (n + 1)).carrier
          ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹))) →
        ∃ (F : ∀ n, Qc CylModel (𝓡 3) e8 (bpc N n) ∞)
          (T : ∀ n, Qc CylModel (𝓡 3) e8 (N n).aeb ∞)
          (E : ℕ → Qc CylModel CylModel e8 e8 ∞),
          (∀ n (p : e8), 0 < p.2 → (F n p : M) = T n p) ∧
          (∀ n (p : e8),
            -(3 / 4 : ℝ) * (N n).epsilon⁻¹ < ((N n).dD (T n p)).2 ↔
              0 < p.2) ∧
          (∀ n (p : e8), p.2 ≤ 0 →
            (F (n + 1) ((E n).symm p) : M) = F n p) ∧
          (∀ n (p : e8), p.2 ≤ 0 → ((E n).symm p).2 < 0) ∧
          (∀ n, Disjoint (bpc N n : Set M)
            ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹)) ∧
          (∀ p : e8, (F 0 p : M) = T 0 p) ∧
          range (fun q : aZ => (F 0 (q, 0) : M)) =
            range (fun q : aZ =>
              (N 0).cO (q, -(3 / 4 : ℝ) * (N 0).epsilon⁻¹)) ∧
          (∀ p : e8, ((N 0).dD (T 0 p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (N 0).dD (T 0 p) =
              (p.1, -(3 / 4 : ℝ) * (N 0).epsilon⁻¹ + p.2) := by
  classical
  obtain ⟨ε₀, hε₀, cQ, bLA⟩ := rW8.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N hε hneg ars kO
  let b (n : ℕ) : ℝ := -(3 / 4 : ℝ) * (N n).epsilon⁻¹
  let a : ℝ := -(7 / 8 : ℝ) * (N 0).epsilon⁻¹
  have hb (n : ℕ) : b n ∈ Ioo (-(N n).epsilon⁻¹) (N n).epsilon⁻¹ := by
    have hi := inv_pos.mpr (N n).epsilon_pos
    dsimp [b]
    constructor <;> linarith
  have hbq (n : ℕ) : b n < -(N n).epsilon⁻¹ / 2 := by
    have hi := inv_pos.mpr (N n).epsilon_pos
    dsimp [b]
    linarith
  have ha : a ∈ Ioo (-(N 0).epsilon⁻¹) (N 0).epsilon⁻¹ := by
    have hi := inv_pos.mpr (N 0).epsilon_pos
    dsimp [a]
    constructor <;> linarith
  have hab : a < b 0 := by
    have hi := inv_pos.mpr (N 0).epsilon_pos
    dsimp [a, b]
    linarith
  let L := (N 0).region (-(N 0).epsilon⁻¹) a
  let S := range (fun q : aZ => (N 0).cO (q, a))
  let Data (n : ℕ) :=
    Qc CylModel (𝓡 3) e8 (bpc N n) ∞ ×
    Qc CylModel (𝓡 3) e8 (N n).aeb ∞ × Set M × ℝ
  let Good (n : ℕ) (d : Data n) : Prop :=
    0 < d.2.2.2 ∧ IsCompact d.2.2.1 ∧
    frontier d.2.2.1 ⊆ S ∪ range (fun q : aZ => (N n).cO (q, b n)) ∧
    (bpc N n : Set M) = (L ∪ d.2.2.1) ∪ (N n).region (b n) (N n).epsilon⁻¹ ∧
    Disjoint ((N n).region (b n) (N n).epsilon⁻¹) d.2.2.1 ∧
    (∀ q t, t ∈ Ioo (-(N n).epsilon⁻¹) (N n).epsilon⁻¹ →
      b n - d.2.2.2 < t → t ≤ b n → (N n).cO (q, t) ∈ d.2.2.1) ∧
    (∀ p : e8, 0 < p.2 → (d.1 p : M) = d.2.1 p) ∧
    (∀ p : e8, b n < ((N n).dD (d.2.1 p)).2 ↔ 0 < p.2)
  let State (n : ℕ) := {d : Data n // Good n d}
  have l7F (n : ℕ) : Disjoint (N (n + 1)).carrier S := by
    apply ((kO n).closure_right (N (n + 1)).rO).mono_right
    rintro x ⟨q, rfl⟩
    have h := (N 0).gJR (fun _ => a) (fun _ => ha) q
    have hEq : (N 0).bUg (fun _ => a) = L := by
      ext x
      exact ⟨fun hx => ⟨hx.1, ((N 0).aa3 x hx.1).2.1, hx.2⟩,
        fun hx => ⟨hx.1, hx.2.2⟩⟩
    rwa [hEq] at h
  have hnext (n : ℕ) (d : State n) :
      ∃ d' : State (n + 1),
        ∃ E : Qc CylModel CylModel e8 e8 ∞,
          (∀ p : e8, p.2 ≤ 0 → (d'.1.1 (E.symm p) : M) = d.1.1 p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          Disjoint (bpc N n : Set M)
            ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹) := by
    rcases d with ⟨⟨F, T, K, r⟩, hr, hK, cW, hdecomp, j4, ad6, htail, kH⟩
    obtain ⟨F', T', K', r', E, hr', hK', arA, dbB, bp0, cgE, cfi,
      bCC, l7G, hE', dbC⟩ := bLA (N n) (N (n + 1)) (hε n) (hε (n + 1))
      (hneg n) (ars n) (b n) (b (n + 1)) (hb n) (hb (n + 1)) (hbq n) (hbq (n + 1))
      (bpc N n) L K S (l7H N n) F T htail kH
      hK cW hdecomp (l7F n) (kO n) j4 r hr ad6
    exact ⟨⟨⟨F', T', K', r'⟩, hr', hK', arA, dbB, bp0, cgE, cfi, bCC⟩,
      E, l7G, hE', dbC⟩
  let K₀ := (N 0).b6u (fun _ => a) (fun _ => b 0)
  have hK₀ : IsCompact K₀ := (N 0).fjT (fun _ => a) (fun _ => b 0)
    continuous_const continuous_const (fun _ => ha) (fun _ => hb 0) (fun _ => hab)
  have aJg : frontier K₀ ⊆ S ∪
      range (fun q : aZ => (N 0).cO (q, b 0)) :=
    (N 0).iAw (fun _ => a) (fun _ => b 0)
      continuous_const continuous_const (fun _ => ha) (fun _ => hb 0) (fun _ => hab)
  have l7I : (N 0).carrier = (L ∪ K₀) ∪ (N 0).region (b 0) (N 0).epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have ht := ((N 0).aa3 x hx).2
      by_cases nW : ((N 0).dD x).2 < a
      · exact Or.inl (Or.inl ⟨hx, ht.1, nW⟩)
      by_cases tW : b 0 < ((N 0).dD x).2
      · exact Or.inr ⟨hx, tW, ht.2⟩
      exact Or.inl (Or.inr ⟨hx, le_of_not_gt nW, le_of_not_gt tW⟩)
    · rintro ((hx | hx) | hx) <;> exact hx.1
  have gJS : Disjoint ((N 0).region (b 0) (N 0).epsilon⁻¹) K₀ := by
    apply disjoint_left.mpr
    exact fun x hx hk => not_lt_of_ge hk.2.2 hx.2.1
  have iAx (q : aZ) (t : ℝ)
      (ht : t ∈ Ioo (-(N 0).epsilon⁻¹) (N 0).epsilon⁻¹)
      (nW : b 0 - (b 0 - a) < t) (tW : t ≤ b 0) : (N 0).cO (q, t) ∈ K₀ :=
    ((N 0).iAy (fun _ => a) (fun _ => b 0) ht).mpr
      ⟨by linarith, tW⟩
  obtain ⟨r₀, T₀, hr₀, l7J, l7K, cml⟩ :=
    (N 0).dRT (fun _ => b 0)
    contMDiff_const (fun _ => hb 0)
  have iAz (p : e8) : b 0 < ((N 0).dD (T₀ p)).2 ↔
      0 < p.2 := by simpa only [not_le] using not_congr (cml p)
  let d₀ : State 0 := ⟨⟨T₀, T₀, K₀, b 0 - a⟩, sub_pos.mpr hab, hK₀, aJg,
    l7I, gJS, iAx, fun _ _ => rfl, iAz⟩
  let d : ∀ n, State n := Nat.rec d₀ (fun n d => (hnext n d).choose)
  let E (n : ℕ) := (hnext n (d n)).choose_spec.choose
  have hstep (n : ℕ) :
      (∀ p : e8, p.2 ≤ 0 → ((d (n + 1)).1.1 ((E n).symm p) : M) = (d n).1.1 p) ∧
      (∀ p : e8, p.2 ≤ 0 → ((E n).symm p).2 < 0) ∧
      Disjoint (bpc N n : Set M)
        ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹) :=
    (hnext n (d n)).choose_spec.choose_spec
  refine ⟨fun n => (d n).1.1, fun n => (d n).1.2.1, E, ?_, ?_,
    fun n => (hstep n).1, fun n => (hstep n).2.1, fun n => (hstep n).2.2,
    fun _ => rfl, ?_, l7J, r₀, hr₀, l7K⟩
  · intro n
    exact (d n).property.2.2.2.2.2.2.1
  · intro n
    exact (d n).property.2.2.2.2.2.2.2
  · exact (N 0).ig1 _ (b 0) (hb 0) T₀ T₀
      (fun _ _ => rfl) iAz
end PoincareMT.d9
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem kgu
    {E ι : Type*} [Qb E] [Zero E] [Finite ι]
    {A B D : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (C : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ D i)
    (r : E → E) (hr : ∀ i x, r (C i x) = H i x) (y : E) :
    ((⋃ i, D i) ∩ r ⁻¹' {y}).Finite ∧
      ((⋃ i, D i) ∩ r ⁻¹' {y}).ncard ≤ Nat.card ι := by
  classical
  let q : ι → E := fun i => if hy : y ∈ B i then C i ((H i).symm ⟨y,hy⟩) else 0
  have hsub : ((⋃ i, D i) ∩ r ⁻¹' {y}) ⊆ range q := by
    rintro x ⟨hx,hxy⟩
    change r x = y at hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    let z := (C i).symm ⟨x,hi⟩
    have he : (H i z : E) = y := by
      rw [← hr]
      change r (C i ((C i).symm ⟨x,hi⟩)) = y
      simpa only [(C i).apply_symm_apply] using hxy
    have hy : y ∈ B i := he ▸ (H i z).property
    have hz : z = (H i).symm ⟨y,hy⟩ := by
      apply (H i).injective
      rw [(H i).apply_symm_apply]
      exact Subtype.ext he
    refine ⟨i,?_⟩
    dsimp only [q]
    rw [dif_pos hy,← hz]
    exact congrArg Subtype.val ((C i).apply_symm_apply ⟨x,hi⟩)
  refine ⟨(finite_range q).subset hsub,(ncard_le_ncard hsub (finite_range q)).trans ?_⟩
  rw [← image_univ]
  exact (ncard_image_le (finite_univ : (univ : Set ι).Finite)).trans (by rw [ncard_univ])
theorem aaWg
    {E ι : Type*} [Qb E] {A B D : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (C : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ D i)
    (r : E → E) (hr : ∀ i x, r (C i x) = H i x) :
    r '' (⋃ i, as0 (C i)) = ⋃ i, as0 (H i) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,⟨⟨a,b⟩,rfl⟩⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,⟨(a,b),(hr i _).symm⟩⟩
  · intro hy
    obtain ⟨i,⟨⟨a,b⟩,rfl⟩⟩ := mem_iUnion.mp hy
    exact ⟨aEG (C i) a b,mem_iUnion.mpr ⟨i,⟨(a,b),rfl⟩⟩,hr i _⟩
theorem aaWf
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A D : ι → Set E}
    (C : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ D i) (hC : ∀ i, (C i).f8)
    {r : E → E} (hr : fF r (⋃ i, D i)) :
    fF r (⋃ i, as0 (C i)) := by
  obtain ⟨K,hK,hKs⟩ := gTa C hC
  rw [← hKs]
  exact hr.restrict K hK (hKs.subset.trans (iUnion_mono (fun i => eCw (C i))))
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVM
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (s : Bool → K.acf 3)
    (D : ∀ i, axw K g S (s i).1) (k : ∀ i, (D i).aP7)
    (A B : Bool → Set E) (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (G : ∀ i, Square ≃ₜ (D i).carrier (k i))
    (hMB : ∀ i, (D i).carrier (k i) ⊆ B i) (flip side : Bool → Bool)
    (hW : ∀ i x, (G i x : E) ∈ (D i).arc ((D i).cap (k i) false) ↔ (x : ℝ × ℝ).2 = 0)
    (hZ : ∀ i x, (G i x : E) ∈ (D i).arc ((D i).cap (k i) true) ↔ (x : ℝ × ℝ).2 = 1)
    (hL : ∀ i b x, (G i x : E) ∈ (D i).side (k i) b ↔ (x : ℝ × ℝ).1 = if b then 1 else 0)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G i ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G i _).property⟩ : E × ℝ) =
        ((G i ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    (axC : ∀ i b t, (G i (ag3 b t) : E) =
      AffineMap.lineMap (G i (ag3 b 0) : E) (G i (ag3 b 1) : E) (t : ℝ))
    (t u : I) (hpoint : (G false (ag3 (side false) t) : E) = G true (ag3 (side true) u))
    (kO : g (G false (ag3 (side false) t)) ∉ S) :
    (G false (ag3 (side false) t) : E) ∈ akL (H false) ↔
      (G true (ag3 (side true) u) : E) ∈ akL (H true) := by
  obtain ⟨heq,_⟩ := qYP K g hgi s D k A B
    H G hMB flip side hW hZ hL oA axC t u hpoint kO
  exact aaVN A B
    (fun i => (D i).carrier (k i)) (fun i => (D i).side (k i) (side i))
    H G hMB flip side oA (fun i => axC i (side i))
    (fun i => (D i).mNg (k i) (G i) (hW i) (hZ i) (hL i) (side i))
    heq t u hpoint
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def bYN : I := ⟨1/2,by norm_num⟩
@[simp] theorem aaVh (b : Bool) : afQ b bYN = bYN := by
  apply Subtype.ext
  cases b
  · rfl
  · change 1-(1/2 : ℝ) = 1/2
    norm_num
def bYO {E : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) : B :=
  H ⟨((H.symm x : E × ℝ).1,bYN),(H.symm x).property.1,bYN.property⟩
theorem aaVi {E : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : Continuous (bYO H) := by
  unfold bYO
  fun_prop
theorem aaAz {E : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    beA H (bYO H x) = bYO H x := by
  apply (kgq H _).mpr
  simp only [bYO,H.symm_apply_apply]
  rfl
theorem kgr
    {E : Type*} [Qb E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u t : I) :
    (bYO H ⟨G ⟨(u,t),u.property,t.property⟩,hMB (G _).property⟩ : E) =
      G ⟨(u,bYN),u.property,bYN.property⟩ := by
  have h0 := dYv H G hMB flip oA u t
  have h1 := dYv H G hMB flip oA u bYN
  apply congrArg (fun x : B => (x : E)) (a₂ :=
    ⟨G ⟨(u,bYN),u.property,bYN.property⟩,hMB (G _).property⟩)
  apply H.symm.injective
  apply Subtype.ext
  simp only [bYO,H.symm_apply_apply,h0,h1,aaVh]
theorem aaVj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B M : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip b : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ t, (G (ag3 b t) : E) =
      AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ))
    (t : I) :
    (bYO H ⟨G (ag3 b t),hMB (G _).property⟩ : E) =
      (1/2 : ℝ) • ((G (ag3 b t) : E) +
        beA H ⟨G (ag3 b t),hMB (G _).property⟩) := by
  have hmid : (bYO H ⟨G (ag3 b t),hMB (G _).property⟩ : E) =
      G (ag3 b bYN) := by
    cases b
    · exact kgr H G hMB flip oA 0 t
    · exact kgr H G hMB flip oA 1 t
  rw [hmid,kH bYN,
    iQe H G hMB flip b oA kH t]
  change AffineMap.lineMap _ _ (1/2 : ℝ) = _
  simp only [AffineMap.lineMap_apply_module]
  module
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab7g
    {ι κ η : Type*} [Fintype η]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    (j : η → (ℝ × ℝ) → X0) (hj : ∀ i, e5 e (j i) Ann)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Ann => j i z))
    (hjR : ∀ i, MapsTo (j i) Ann R)
    (lW : ∀ i, ∀ z : Ann,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)))
    (q : η → (ℝ × ℝ) → X0) (hq : ∀ i, e5 d (q i) Ann)
    (v : η → C(Ann, X0)) (hv : ∀ i, ∀ z : Ann, q i z = v i z)
    (zW : ∀ i, ∀ z : Ann, (Q0 (v i z)).1.2 =
      (Q0 (q5 phi (j i z))).1.2)
    (H : ∀ i, (⟨fun z : Ann => q5 phi (j i z),
      (q5 phi).continuous.comp (hj i).continuousOn.domRestrict⟩ :
      C(Ann, X0)).HomotopyRel (v i) dO.bpH)
    {cut alpha beta : ℝ} (aal : cut < alpha) (hab : alpha ≤ beta) (aam : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (e3C : ∀ i, ∀ z : Ann, (Q0 (v i z)).2 ∈ AddCircle.nV p alpha beta) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      wM psi = wM phi ∧
      (∀ i, ∀ z : Ann, q5 psi (j i z) = v i z) ∧
      (R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) ∧
      ∃ G : (q5 phi).HomotopyRel
          (q5 psi) (interior R)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1.2 = wM phi x) ∧
        ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let : Fact (0 < p) := ⟨by norm_num⟩
  let u (i : η) : C(Ann, X0) := ⟨fun z => q5 phi (j i z),
    (q5 phi).continuous.comp (hj i).continuousOn.domRestrict⟩
  have hex (i : η) := rsY
    hd jw (hj i) (hq i) (hv i) (zW i) (H i)
  choose w hw fyr e46 a94 using hex
  have ieO (i : η) (z : Ann)
      (hz : depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1) : w i z = 0 := by
    apply e46 i z
    rcases hz with hz | hz
    · exact Or.inl ((dO.beC false).symm.subset hz)
    · exact Or.inr ((dO.beC true).symm.subset hz)
  obtain ⟨W, hW, cUa, nal, gdq⟩ :=
    ab7d e heR j hj hji hjR lW hdis
      w hw (fun i z hz => fyr i ⟨z, hz⟩) ieO
  let wn (i : η) : C(Ann, ℝ) := ⟨fun z => w i z 2,
    (continuous_apply 2).comp (hw i).continuousOn.domRestrict⟩
  have hwn (i : η) (z : Ann) : (wn i z : C0) = (Q0 (v i z)).2 - (Q0 (u i z)).2 := by
    have h := congrArg (fun x : X0 => (Q0 x).2) ((a94 i z).trans (hv i z))
    rw [c5Y] at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  have nao (i : η) := ab67
    (u i) (v i) aal hab aam (fun z => hR (hjR i z.property))
    (e3C i) (wn i) (hwn i) (fun z hz => congrFun (e46 i z hz) 2)
  obtain ⟨V, eEy, _, e4O, _, bWj, _, nap, naq⟩ :=
    ab7f hd jw heR aal hab aam hR
      W hW gdq nal
  have gdr (i : η) (z : Ann) : V (j i z) = w i z := by
    rw [nap (j i z) (hjR i z.property) (by
      rw [cUa i z]
      exact (nao i z).2), cUa i z]
  obtain ⟨psi, aad, aXE, auY, aap, oA, _, _⟩ :=
    jw.rsj hd F V eEy e4O bWj
  let G : (q5 phi).HomotopyRel
      (q5 psi) (interior R)ᶜ := {
    toFun := fun z => aOP
      ((z.1 : ℝ) • V z.2, q5 phi z.2)
    continuous_toFun := aOP.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).smul
        (V.continuous.comp continuous_snd)).prodMk
        ((q5 phi).continuous.comp continuous_snd))
    map_zero_left := by
      intro x
      change aOP ((0 : ℝ) • V x, _) = _
      rw [zero_smul, d0m]
    map_one_left := by
      intro x
      change aOP ((1 : ℝ) • V x, _) = _
      rw [one_smul]
      exact (oA x).symm
    prop' := by
      intro t x hx
      change aOP ((t : ℝ) • V x, _) = _
      rw [bWj x hx, smul_zero, d0m] }
  have dKj (t : unitInterval) (x : X0) (hx : x ∈ R) :
      (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta := naq x hx t
  refine ⟨psi, aad, aXE, auY, aap, ?_, ?_, G, ?_, dKj⟩
  · intro i z
    rw [oA, gdr]
    exact (a94 i z).trans (hv i z)
  · intro x hx
    have h := dKj 1 x hx
    rw [G.apply_one] at h
    exact h
  · intro t x
    change (Q0 (aOP
      ((t : ℝ) • V x, q5 phi x))).1.2 = _
    rw [c5Y]
    simp only [Pi.smul_apply, smul_eq_mul, e4O, mul_zero, AddCircle.coe_zero, add_zero]
    exact (bnI phi x).symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
private theorem ab66
    {E Y : Type*} [Qb E] [Qb Y]
    (g : C(E, Y)) (hg : IsCoveringMap g) (b : C(unitInterval, E)) (y : Y)
    (F : (g.comp b).HomotopyRel (ContinuousMap.const unitInterval y)
      ({0, 1} : Set unitInterval)) : b 0 = b 1 := by
  have h0 : (g.comp b) 0 = g (b 0) := rfl
  have h1 : y = g (b 0) :=
    (F.fst_eq_snd (show (0 : unitInterval) ∈ ({0, 1} : Set unitInterval) from
      Or.inl rfl)).symm
  have hb : b = hg.liftPath (g.comp b) (b 0) h0 :=
    (hg.eq_liftPath_iff' h0).mpr ⟨rfl, rfl⟩
  have he := hg.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ (b 0) h0 h1
  rw [← hb, hg.liftPath_const h1] at he
  exact he.symm
theorem ab3n
    (psi : C(H0, H0)) {R : Set X0}
    (g : C(frontier R, C0 × C0)) (hg : IsCoveringMap g)
    (ag6 : ∀ x : frontier R, g x = (Q0 (q5 psi x)).1)
    (k : C(unitInterval, X0)) (hne : k 0 ≠ k 1) (v : X0)
    (F : ((q5 psi).comp k).HomotopyRel
      (ContinuousMap.const unitInterval v) ({0, 1} : Set unitInterval)) :
    ¬ ∃ b : C(unitInterval, frontier R),
      Nonempty (((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier R, X0)).comp b).HomotopyRel
        k ({0, 1} : Set unitInterval)) := by
  rintro ⟨b, ⟨G⟩⟩
  let tangent : C(X0, C0 × C0) := ⟨fun x => (Q0 x).1, by fun_prop⟩
  let ambient := q5 psi
  let incl : C(frontier R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  have hstart : tangent.comp (ambient.comp (incl.comp b)) = g.comp b := by
    apply ContinuousMap.ext
    intro t
    exact (ag6 (b t)).symm
  have j6 : tangent.comp (ContinuousMap.const unitInterval v) =
      ContinuousMap.const unitInterval (tangent v) := rfl
  let contraction := ((G.compContinuousMap ambient).trans F).compContinuousMap tangent
  have hb := ab66 g hg b (tangent v)
    (contraction.cast hstart j6)
  have he0 := G.fst_eq_snd (show (0 : unitInterval) ∈ ({0, 1} : Set unitInterval) from Or.inl rfl)
  have he1 := G.fst_eq_snd (show (1 : unitInterval) ∈ ({0, 1} : Set unitInterval) from Or.inr rfl)
  exact hne (he0.symm.trans ((congrArg Subtype.val hb).trans he1))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
def nbj
    {ι : Type*} (e : ι → Qa X0 V3) (R : Set X0)
    (j : ℝ × ℝ → X0) (c : C(Ann, unitInterval × C0)) : Prop :=
  ∀ xi : C0, ∃ (n : ℕ) (arc : Fin n → C(unitInterval, Ann))
      (param : Fin n → ℝ → ℝ × ℝ),
    (∀ i, Topology.IsEmbedding (arc i)) ∧
    (∀ i, fF (param i) (Icc (0 : ℝ) 1)) ∧
    (∀ i (t : unitInterval), param i t = (arc i t : ℝ × ℝ)) ∧
    (∀ i, e5 e (j ∘ param i) (Icc (0 : ℝ) 1)) ∧
    Pairwise (fun i k => Disjoint (range (arc i)) (range (arc k))) ∧
    (⋃ i, range (arc i)) = {z | (c z).2 = xi} ∧
    ∀ i t, j (arc i t) ∈ frontier R ↔ t = 0 ∨ t = 1
def dKk
    {ι : Type*} (e : ι → Qa X0 V3) (R : Set X0)
    (j : ℝ × ℝ → X0) (oF : C(H0, H0)) (c : C(Ann, unitInterval × C0)) : Prop :=
  ∀ xi : C0, ∃ (n : ℕ) (arc : Fin n → C(unitInterval, Ann))
      (param : Fin n → ℝ → ℝ × ℝ),
    (∀ i, Topology.IsEmbedding (arc i)) ∧
    (∀ i, fF (param i) (Icc (0 : ℝ) 1)) ∧
    (∀ i (t : unitInterval), param i t = (arc i t : ℝ × ℝ)) ∧
    (∀ i, e5 e (j ∘ param i) (Icc (0 : ℝ) 1)) ∧
    Pairwise (fun i k => Disjoint (range (arc i)) (range (arc k))) ∧
    (⋃ i, range (arc i)) = {z | (c z).2 = xi} ∧
    (⋃ i, range (fun t : unitInterval => j (arc i t))) =
      j '' Ann ∩ {x | (Q0 (q5 oF x)).1.1 = xi} ∧
    ∀ i t, j (arc i t) ∈ frontier R ↔ t = 0 ∨ t = 1
theorem nbj.installed
    {ι : Type*} {e : ι → Qa X0 V3} {R : Set X0}
    {j : ℝ × ℝ → X0} {c : C(Ann, unitInterval × C0)}
    (awT : nbj e R j c)
    (oF : C(H0, H0)) {aeY awi : ℝ} {theta : C0}
    (oA : ∀ z : Ann, q5 oF (j z) =
      bw4 aeY awi theta (c z)) :
    dKk e R j oF c := by
  intro xi
  obtain ⟨n, arc, param, hi, hPL, u7, duo, hdis, oL, rP⟩ := awT xi
  have zW (z : Ann) : (Q0 (q5 oF (j z))).1.1 = (c z).2 := by
    rw [oA, c52]
  refine ⟨n, arc, param, hi, hPL, u7, duo, hdis, oL, ?_, rP⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    refine ⟨⟨arc i t, (arc i t).property, rfl⟩, ?_⟩
    change (Q0 (q5 oF (j (arc i t)))).1.1 = xi
    rw [zW]
    exact oL.subset (mem_iUnion.mpr ⟨i, t, rfl⟩)
  · rintro ⟨⟨z, hz, rfl⟩, hxi⟩
    have e4I : (c ⟨z, hz⟩).2 = xi := (zW ⟨z, hz⟩).symm.trans hxi
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp (oL.symm.subset e4I)
    exact mem_iUnion.mpr ⟨i, t, congrArg (fun y : Ann => j y) ht⟩
theorem ab7a
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi psi : C(H0, H0))
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    {R A : Set X0} (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other})))
    (hcover : IsCoveringMap (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (H : Ann ≃ₜ S) (j : ℝ × ℝ → X0) (hj : e5 e j Ann)
    (hJ : ∀ z : Ann, j z = (H z : X0))
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X0) ∈ frontier R)
    {cut alpha beta : ℝ} (aal : cut < alpha) (e5c : alpha < beta)
    (aam : beta < cut + p)
    (hR : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG psi ⁻¹' {(alpha : C0), (beta : C0)}) :
    let u : C(Ann, X0) := ⟨fun z => q5 psi (j z),
      (q5 psi).continuous.comp hj.continuousOn.domRestrict⟩
    ∃ (q : ℝ × ℝ → X0) (v : C(Ann, X0)) (w : ℝ × ℝ → V3),
      e5 d q Ann ∧ (∀ z : Ann, q z = v z) ∧
      fF w Ann ∧
      (∀ z : Ann, w z 1 = 0) ∧
      (∀ z : Ann, z ∈ dO.bpH → w z = 0) ∧
      (∀ z : Ann, aOP (w z, u z) = q z) ∧
      Nonempty (u.HomotopyRel v dO.bpH) ∧
      (∀ z : Ann, (Q0 (v z)).1.2 = theta) ∧
      ∃ aeY ∈ ({alpha, beta} : Set ℝ), ∃ awi ∈ ({alpha, beta} : Set ℝ),
        ∃ c : C(Ann, unitInterval × C0), IsCoveringMap c ∧
          v = (bw4 aeY awi theta).comp c ∧
          nbj e R j c := by
  intro u
  obtain ⟨aeY, aPB, awi, bov, c, hc, q, hq, abR, ⟨Hv⟩, awT⟩ :=
    ab7b hd phi psi aad heR hA hAR
      nT hne hreg hN cW hcover hS xO H j hj hJ hmark
      aal e5c aam hR bex
  let v := (bw4 aeY awi theta).comp c
  have hv (z : Ann) : q z = v z := abR z
  have lX (z : Ann) : (Q0 (v z)).1.2 = theta :=
    congrArg (fun x : (C0 × C0) × C0 => x.1.2)
      (c52 aeY awi theta (c z))
  have zW (z : Ann) : (Q0 (q5 psi (j z))).1.2 = theta := by
    rw [hJ, ← bnI]
    exact (hS (H z).property).2
  obtain ⟨w, hw, fyr, ab7c, a94⟩ :=
    rsY hd aad hj hq hv
      (fun z => (lX z).trans (zW z).symm) Hv
  exact ⟨q, v, w, hq, hv, hw, fyr, ab7c, a94, ⟨Hv⟩, lX,
    aeY, aPB, awi, bov, c, hc, rfl, awT⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
noncomputable def cxq : C(E3, X0) :=
  ⟨fun z => (Q0).symm ((((z.1.1 : C0), (z.1.2 : C0))), (z.2 : C0)), by fun_prop⟩
set_option backward.isDefEq.respectTransparency false in
theorem adW.ab6r
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {P : Set X0}
    (ball : adW e P (frontier P)) (he : j3 e P)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (ab6y : P ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (ibQ : P ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (ab6z : P ⊆ aau phi ⁻¹' AddCircle.nV p u v)
    (aCm : C(frontier P, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier P, Q0 (q5 phi x) =
      (((((aCm x : E3).1.1) : C0), (((aCm x : E3).1.2) : C0)),
        (((aCm x : E3).2) : C0)))
    (hc : IsCoveringMap aCm) :
    ∃ (H : ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ≃ₜ P) (f : C(P, X0)),
      aa8 e d
        (⟨fun x => (⟨f x, mem_univ _⟩ : (univ : Set X0)),
          f.continuous.subtype_mk _⟩ : C(P, (univ : Set X0))) ∧
      (∀ x, f x = cxq (H.symm x)) ∧
      (range f = cxq '' ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
      (∀ x : P, (x : X0) ∈ interior P ↔
        (H.symm x : E3) ∈ interior ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
      ∃ F : (⟨fun x : P => q5 phi x,
          (q5 phi).continuous.comp continuous_subtype_val⟩ : C(P, X0)).HomotopyRel
          f ((Subtype.val : P → X0) ⁻¹' frontier P),
        ∀ t x, F (t, x) ∈ cxq ''
          ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
  classical
  let Box : Set E3 := (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta
  obtain ⟨H, param, u7, gXy, ab6A, bDZ⟩ :=
    ball.ab5B hd jw huv hab aal apq kJ fO
      aCm hvalue hc
  let f : C(P, X0) :=
    ⟨fun x => cxq (H.symm x), by fun_prop⟩
  let fu : C(P, (univ : Set X0)) :=
    ⟨fun x => ⟨f x, mem_univ _⟩, f.continuous.subtype_mk _⟩
  have m5s : j3 d (univ : Set X0) :=
    ⟨hd.domain.cover, hd.domain.compatible, isClosed_univ, by simp⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ :=
    ((aa2 huv).prod (aa2 hab)).prod
      (aa2 aal)
  let x0 : P := ball.parametrization ⟨0, by simp⟩
  let q (z : E3) : P := if hz : z ∈ Box then H ⟨z, hz⟩ else x0
  have hq (z : Box) : q z = H z := by
    simp only [q, dif_pos z.property]
    rfl
  have hqc : ContinuousOn q Box := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact H.continuous.congr (fun z => (hq z).symm)
  have akv : e5 e (fun z => (q z : X0)) K.space := by
    apply (u7.restrict_finite K hK hKB.subset).congr
    intro z hz
    change param z = (q z : X0)
    rw [hq ⟨z, hKB.subset hz⟩]
    exact gXy ⟨z, hKB.subset hz⟩
  have gcW : e5 d (fun z => (fu (q z) : X0)) K.space := by
    apply (rsu hd K hK).congr
    intro z hz
    change cxq z = cxq (H.symm (q z))
    rw [hq ⟨z, hKB.subset hz⟩, H.symm_apply_apply]
  have hsurj : Function.Surjective (fun z : K.space => q z) := by
    intro x
    refine ⟨⟨H.symm x, hKB.symm.subset (H.symm x).property⟩, ?_⟩
    change q (H.symm x) = x
    rw [hq (H.symm x), H.apply_symm_apply]
  have hqi : IsEmbedding (fun z : K.space => q z) := by
    have h := H.isEmbedding.comp (Homeomorph.setCongr hKB).isEmbedding
    have heq : (fun z : K.space => q z) = H ∘ Homeomorph.setCongr hKB := by
      funext z
      exact hq ⟨z, hKB.subset z.property⟩
    rw [heq]
    exact h
  have asx : aa8 e d fu := by
    apply gXQ (E := E3) e d he m5s fu
    intro x
    obtain ⟨z, hz⟩ := hsurj x
    exact ⟨K, q, z, hK, hqc.mono hKB.subset, hqi, hz,
      hsurj.range_eq.symm ▸ Filter.univ_mem, akv, gcW⟩
  have hclosed : IsClosed Box := (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  have hinterior (x : P) : (x : X0) ∈ interior P ↔ (H.symm x : E3) ∈ interior Box := by
    have cW := ab6A (H.symm x)
    rw [gXy, H.apply_symm_apply] at cW
    rw [mem_frontier_iff_notMem_interior x.property,
      mem_frontier_iff_notMem_interior (H.symm x).property] at cW
    exact not_iff_not.mp cW
  have hrange : range f = cxq '' Box := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨H.symm x, (H.symm x).property, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨H ⟨z, hz⟩, ?_⟩
      change cxq (H.symm (H ⟨z, hz⟩)) = _
      rw [H.symm_apply_apply]
  obtain ⟨old, rsJ, ab6B, _⟩ := rsx phi
    fO kJ apq ab6y ibQ ab6z
  have hold (x : P) : cxq (old x) = q5 phi x := by
    apply (Q0).injective
    change Q0 ((Q0).symm _) = _
    rw [(Q0).apply_symm_apply]
    exact (ab6B x).symm
  have ab6C (x : P) (hx : (x : X0) ∈ frontier P) : old x = (H.symm x : E3) := by
    apply kqd apq kJ fO (rsJ x) (H.symm x).property
    change cxq (old x) = cxq (H.symm x)
    rw [hold, bDZ ⟨x, hx⟩]
    apply (Q0).injective
    change Q0 (q5 phi x) = Q0 ((Q0).symm _)
    rw [(Q0).apply_symm_apply]
    exact hvalue ⟨x, hx⟩
  let aSQ (t : unitInterval) (x : P) : E3 :=
    (1 - (t : ℝ)) • old x + (t : ℝ) • (H.symm x : E3)
  have bVT (t : unitInterval) (x : P) : aSQ t x ∈ Box :=
    (((convex_Icc u v).prod (convex_Icc a b)).prod (convex_Icc alpha beta))
      (rsJ x) (H.symm x).property (sub_nonneg.mpr t.property.2) t.property.1
        (sub_add_cancel _ _)
  let F : (⟨fun x : P => q5 phi x,
      (q5 phi).continuous.comp continuous_subtype_val⟩ : C(P, X0)).HomotopyRel
      f ((Subtype.val : P → X0) ⁻¹' frontier P) :=
    { toFun := fun z => cxq (aSQ z.1 z.2)
      continuous_toFun := by dsimp [aSQ]; fun_prop
      map_zero_left := by intro x; simpa [aSQ] using hold x
      map_one_left := by intro x; simp [aSQ, f]
      prop' := by
        intro t x hx
        change cxq (aSQ t x) = q5 phi x
        dsimp [aSQ]
        rw [← ab6C x hx, ← add_smul, sub_add_cancel, one_smul, hold] }
  exact ⟨H, f, asx, fun _ => rfl, hrange, hinterior, F,
    fun t x => ⟨aSQ t x, bVT t x, rfl⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
structure cp2 {α β : Type*}
    {e : α → Qa X V3}
    {d : β → Qa X V3} {phi : C(H, H)}
    (M : eEn e d phi) (uv : ℝ × ℝ) where
  ordered : uv.1 < uv.2
  short : uv.2 < uv.1 + p
  cE9 : frontier (wQ M.eta uv.1 uv.2) ≃ₜ
    frontier (wQ (ContinuousMap.id H) uv.1 uv.2)
  m8o : ∀ x : frontier (wQ M.eta uv.1 uv.2),
    (x : X) ∈ frontier R → (cE9 x : X) = x
  m8p : ∀ theta (lX : theta ∈ ({(M.a : C), (M.b : C)} : Set C))
    (x : v7 M.eta theta) (hx : (x : X) ∈ frontier (wQ M.eta uv.1 uv.2)),
    (cE9 ⟨x, hx⟩ : X) = bw2 theta ((M.annuli theta lX).symm x)
  abWg : (M.eta.comp (b77 M.eta uv.1 uv.2)).HomotopyRel
    ((b77 (ContinuousMap.id H) uv.1 uv.2).comp
      ⟨cE9, cE9.continuous⟩) {x | (x : X) ∈ frontier R}
  iZF : V2 × ℝ → X
  rE_pl : e5 e iZF (Q ×ˢ I)
  rE_exact : ∀ z : Q ×ˢ I,
    (eEs ordered short cE9 z : X) = iZF z
  disk : V2 → X
  abWi : e5 e disk D
  abWj : Topology.IsEmbedding (fun z : D => disk z)
  abWk : MapsTo disk D (wQ M.eta uv.1 uv.2)
  abWl : ∀ z : D, disk z ∈ frontier (wQ M.eta uv.1 uv.2) ↔ (z : V2) ∈ Q
  abWm : ∀ z : Q, disk z =
    (d0e (eEs ordered short cE9) z : X)
  width : ℝ
  anr : 0 < width
  a7g : width ≤ 1 / 2
  product : uY e (wQ M.eta uv.1 uv.2) disk
  rnX : ∀ z ∈ Q, ∀ t ∈ I, product.map (z, t) = iZF (z, width * t)
  roi : ∀ v : ℝ, 0 < v → v ≤ 1 →
    IsOpen ((Subtype.val : wQ M.eta uv.1 uv.2 → X) ⁻¹'
      (product.map '' (D ×ˢ Ioo (-v) v))) ∧
    IsOpen ((Subtype.val : frontier (wQ M.eta uv.1 uv.2) → X) ⁻¹'
      (product.map '' (Q ×ˢ Ioo (-v) v)))
theorem eEn.abWn
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3} {phi : C(H, H)}
    (M : eEn e d phi)
    (hd : aex (Fin 1) (Fin 2) L d)
    (uv : ℝ × ℝ) (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ))) :
    Nonempty (cp2 M uv) := by
  classical
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have ha0 : 0 < M.a := by linarith [M.gcJ.1]
  have hab : M.a < M.b := by linarith [M.gcJ.2, M.gcK.1]
  have hbp : M.b < p := by linarith [M.gcK.2]
  have aQt : ({(uv.1 : C), (uv.2 : C)} : Set C) = {(M.a : C), (M.b : C)} := by
    rcases huv with rfl | rfl
    · rfl
    · simp only [AddCircle.coe_add_period]
      exact pair_comm _ _
  have hc : ∃ c : ℝ, c < uv.1 ∧ uv.1 < uv.2 ∧ uv.2 < c + p := by
    rcases huv with rfl | rfl
    · exact ⟨0, ha0, hab, by simpa using hbp⟩
    · refine ⟨(M.a + M.b) / 2, ?_, ?_, ?_⟩ <;> dsimp <;> linarith
  obtain ⟨c, hca, e4H, hvc⟩ := hc
  have tO : uv.2 < uv.1 + p := by linarith
  let Auv : ∀ theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C),
      Ann ≃ₜ v7 M.eta theta :=
    fun theta lX => M.annuli theta (aQt ▸ lX)
  let quv : ∀ theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C), ℝ × ℝ → X :=
    fun theta lX => M.parametrizations theta (aQt ▸ lX)
  obtain ⟨E, hfix, zW, ⟨G⟩, _⟩ := M.roj uv huv
  have hinj := M.geometry.rnP M.gXI ha0 hab hbp uv huv
  obtain ⟨q, j, hq, hcq, hj, hji, hjN, kZ, lW⟩ :=
    abWo hd M.eta M.ko8 M.gXI
      hca e4H hvc (M.geometry.domains uv huv) hinj (M.geometry.frontiers uv huv)
      Auv quv (fun theta lX => M.m8m theta (aQt ▸ lX))
      (fun theta lX => M.m8n theta (aQt ▸ lX)) E hfix
      (fun theta lX x hx => zW theta (aQt ▸ lX) ⟨x, hx⟩ x.property) G
  have hopen : IsOpen ((Subtype.val : frontier (wQ M.eta uv.1 uv.2) → X) ⁻¹'
      dvj (eEs e4H tO E)) := by
    apply roa
    rw [rog]
    exact roh uv.1 uv.2 e4H tO
  obtain ⟨w, hw, hws, P, abWp, b0D⟩ :=
    abV4 (M.geometry.domains uv huv)
      (bRh M.eta uv.1 uv.2) (eEs e4H tO E)
      (gXL E) q hq hcq hopen j hj hji hjN kZ lW
  exact ⟨{
    ordered := e4H, short := tO, cE9 := E, m8o := hfix
    m8p := zW, abWg := G
    iZF := q, rE_pl := hq, rE_exact := hcq
    disk := j, abWi := hj, abWj := hji, abWk := hjN
    abWl := kZ, abWm := lW
    width := w, anr := hw, a7g := hws, product := P
    rnX := abWp, roi := b0D }⟩
theorem abUA
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ M : eEn e d phi,
      ∀ uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)),
        Nonempty (cp2 M uv) := by
  obtain ⟨M⟩ := abWq e d hd phi jw hI F0
  exact ⟨M, fun uv huv => M.abWn hd uv huv⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acu4
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R F : Set X}
    (hR : IsCompact R) (he : j3 e R)
    (hF : F ⊆ frontier R) (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    {H T : Set P2} (hH : c8 P2 H (frontier H))
    (hT : c8 P2 T (frontier T)) (hHT : H ⊆ interior T)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hJs : J.space = T \ interior H)
    {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g J.space)
    (hfi : InjOn f J.space) (hgi : InjOn g J.space)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g J.space R)
    (hfp : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H)
    (hgp : ∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H)
    (aZ8 : MapsTo f (J.space ∩ frontier T) F)
    (a5U : MapsTo g (J.space ∩ frontier T) F)
    (auI : ∀ x ∈ J.space, ∀ y ∈ J.space, f x = g y →
      (x ∈ frontier H ↔ y ∈ frontier H))
    (C : aIt (T \ interior H) (T \ interior H) f g
      (frontier H ∪ frontier T))
    (D : aIt (T \ interior H) (T \ interior H) g f
      (frontier H ∪ frontier T))
    (a : P2) (fO : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H))) ∩ frontier H = {a})
    (nZ : ∀ x : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
      ∃ y : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier H ∪ frontier T)
    (aqe : ∃ i, Disjoint (C.pieces i) (frontier H))
    (fq : ∀ x ∈ J.space, f x ∈ g '' J.space → f x ∈ frontier R →
      ∃ B : aes e (f '' J.space) (g '' J.space) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space, f x ∈ g '' J.space → f x ∈ interior R →
      Nonempty (aes e (f '' J.space) (g '' J.space) (f x) false)) :
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧ MapsTo k J.space R ∧
      EqOn k f (J.space ∩ frontier H) ∧ MapsTo k (J.space ∩ frontier T) F ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H) ∧
      J.space ∩ k ⁻¹' (g '' J.space) ⊆ J.space ∩ f ⁻¹' (g '' J.space) ∧
      EqOn k f (J.space ∩ k ⁻¹' (g '' J.space)) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (g '' J.space) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' (g '' J.space) : Set P2)) ∧
      (∀ x ∈ J.space, k x ∈ g '' J.space → k x ∈ frontier R →
        ∃ B : aes e (k '' J.space) (g '' J.space) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      ∀ x ∈ J.space, k x ∈ g '' J.space → k x ∈ interior R →
        Nonempty (aes e (k '' J.space) (g '' J.space) (k x) false) := by
  classical
  let := D.dtC
  have apy : ∀ x ∈ T \ interior H, ∀ y ∈ T \ interior H, f x = g y →
      (x ∈ frontier H ∪ frontier T ↔ y ∈ frontier H ∪ frontier T) := by
    intro x hx y hy hxy
    rw [union_comm (frontier H), ← hfp x (hJs.superset hx), ← hgp y (hJs.superset hy), hxy]
  obtain ⟨i, j, D₀, E₀, U₀, V₀, D₁, E₁, U₁, V₁, hD₀, hE₀, hU₀, a5N,
    cLX, cww, i2I, dIo, ksr, hD₁, hE₁, a8F, c4M, egS,
    dtI, gZk, hball, himage, cL3, hrest⟩ :=
    acu5 hH hT hHT C D apy
      (fun x hx y hy hxy ↦ auI x (hJs.superset hx) y (hJs.superset hy) hxy)
      a fO nZ aqe
  have rAP : Disjoint (frontier T) (frontier H) := by
    refine disjoint_left.mpr fun x hxT hxH ↦ ?_
    exact hxT.2 (hHT (hH.1 hxH))
  have lW : frontier T ∪ frontier H ⊆ J.space := by
    intro x hx
    apply hJs.superset
    rcases hx with ht | hh
    · exact ⟨hT.1 ht, fun hi ↦ ht.2 (hHT (interior_subset hi))⟩
    · exact ⟨interior_subset (hHT (hH.1 hh)), hh.2⟩
  have dIn : D₀ ⊆ J.space := fun x hx ↦ hJs.superset
    ⟨(ksr hx).1, fun hi ↦ (ksr hx).2 (interior_subset hi)⟩
  have cL2 : D₁ ⊆ J.space := fun x hx ↦ hJs.superset
    ⟨(gZk hx).1, fun hi ↦ (gZk hx).2 (interior_subset hi)⟩
  have aiE : (⋃ j, D.pieces j) = J.space ∩ f ⁻¹' (g '' J.space) := by
    rw [hJs]
    exact D.cover.symm.trans D.bcY
  have neE : IsClosed ((J.space ∩ f ⁻¹' (g '' J.space)) \ D.pieces j) := by
    simpa only [hJs] using hrest
  obtain ⟨k, hk, hki, hkR, hkH, hkF, aRx, cwq, cpk, dgC, hkb, hki', _⟩ :=
    acu6 hR he hF aRc J J hJ hJ hT
      isClosed_frontier isClosed_frontier rAP isClosed_frontier isClosed_frontier rAP
      lW lW hD₀ hE₀ hU₀ cww i2I a5N cLX hD₁ hE₁ egS
      ((hJs.subset.trans sdiff_subset).trans a8F.symm.subset) c4M
      (hJs.subset.trans sdiff_subset) dIn cL2
      (dIo.mono_right hH.1) (dtI.mono_right hH.1) hball hf hg hfi hgi hfR hgR
      hfp hgp aZ8 a5U himage
      (fun x hx hfg ↦ cL3 x hx (by simpa only [hJs] using hfg)) neE fq hinterior
      D.pieces (fun j ↦ (D.topology j).1.isClosed) D.disjoint aiE (fun j ↦ (D.topology j).2.1)
  exact ⟨k, hk, hki, hkR, hkH, hkF, aRx, cwq, cpk, dgC, hkb, hki'⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {Q : Set X} {j : V2 → X}
noncomputable def a8t (P : uY e Q j) (s : ℝ) (p : P2) : X :=
  P.map (aBM.bBz p,s)
set_option maxHeartbeats 800000 in
theorem ej1 (P : uY e Q j)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    e5 e (a8t P s) Rect ∧
      IsEmbedding (fun p : Rect => a8t P s p) ∧
      MapsTo (a8t P s) Rect Q ∧
      a8t P s '' Rect = P.map '' (Disk ×ˢ {s}) ∧
      (∀ p ∈ Rect, a8t P s p ∈ frontier Q ↔ p ∈ frontier Rect) := by
  let a : V2 →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 s)
  have hsource (p : P2) (hp : p ∈ Rect) : aBM.bBz p ∈ Disk :=
    (aBM.toRectangle_mem_iff _).mp
      ((aBM.toRectangle_fromRectangle p).symm ▸ hp)
  have hF := aBM.i1V.postcomp a
  have hF' := hF
  obtain ⟨K,hK,hKs,_⟩ := hF'
  have hPL : e5 e (a8t P s) Rect := by
    have h := P.polyhedral.afH K hK (hKs.symm ▸ hF)
      (fun p hp => show a (aBM.bBz p) ∈
        Disk ×ˢ Icc (-1 : ℝ) 1 from ⟨hsource p (hKs.subset hp),hs⟩)
    exact hKs ▸ h
  have hinj : InjOn (a8t P s) Rect := by
    intro p hp q hq heq
    have heq' := congrArg Prod.fst (P.injective
      ⟨hsource p hp,hs⟩ ⟨hsource q hq,hs⟩ heq)
    simpa only [aBM.toRectangle_fromRectangle] using
      congrArg aBM.toRectangle heq'
  let : CompactSpace Rect := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hPL,(hPL.continuousOn.domRestrict.isClosedEmbedding
    (fun p q h => Subtype.ext (hinj p.property q.property h))).isEmbedding,
    fun p hp => P.inside ⟨hsource p hp,hs⟩,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨(aBM.bBz p,s),⟨hsource p hp,rfl⟩,rfl⟩
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have hts : t = s := ht
      subst t
      exact ⟨aBM.toRectangle z,aBM.toRectangle_bijOn.1 hz,
        by simp only [a8t,aBM.krd]⟩
  · intro p hp
    change P.map (aBM.bBz p,s) ∈ frontier Q ↔ _
    exact (P.proper _ ⟨hsource p hp,hs⟩).trans (by
      simpa only [aBM.toRectangle_fromRectangle] using
        (aBM.toRectangle_rim_iff (aBM.bBz p)).symm)
theorem krU (P : uY e Q j) :
    Disjoint (a8t P (-(1/2)) '' Rect) (a8t P (1/2) '' Rect) := by
  rw [(ej1 P (by norm_num : -(1/2 : ℝ) ∈ Icc (-1) 1)).2.2.2.1,
    (ej1 P (by norm_num : (1/2 : ℝ) ∈ Icc (-1) 1)).2.2.2.1]
  exact P.acid
theorem nek (P : uY e Q j) :
    (a8t P (-(1/2)) '' Rect) ∪ (a8t P (1/2) '' Rect) = P.agy := by
  rw [(ej1 P (by norm_num : -(1/2 : ℝ) ∈ Icc (-1) 1)).2.2.2.1,
    (ej1 P (by norm_num : (1/2 : ℝ) ∈ Icc (-1) 1)).2.2.2.1,
    ← image_union,← prod_union]
  rfl
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
theorem dKp.aci7
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R Q : Set X} {center : Set P2}
    {c : P2 → P2} {f : P2 → X} {τ : C3 → X}
    (M : dKp c f Q center)
    (hc : fF c source) (hci : InjOn c source)
    (hf : e5 e f Ann) (hfi : InjOn f Ann)
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (j : Bool) (hτ : InjOn τ iG)
    (hpre : Ann ∩ f ⁻¹' (τ '' iG) = c '' source)
    (aer : ∀ p ∈ source, f (c p) = τ (aIu j p)) :
    ∃ k : P2 → X, e5 e k Rect ∧
      IsEmbedding (fun x : Rect => k x) ∧ MapsTo k Rect Q ∧
      (∀ x ∈ Rect, k x ∈ frontier Q ↔ x ∈ frontier Rect) ∧
      k '' Rect = f '' M.carrier ∧ k '' frontier Rect = f '' frontier M.carrier ∧
      k '' (I ×ˢ {(0 : ℝ)}) = f '' (M.carrier ∩ frontier br9) ∧
      k '' (I ×ˢ {(1 : ℝ)}) = f '' (M.carrier ∩ frontier bw7) ∧
      k '' ({(0 : ℝ)} ×ˢ I) = f '' (c '' arm (-1)) ∧
      k '' ({(1 : ℝ)} ×ˢ I) = f '' (c '' arm 1) ∧
      (∀ p ∈ Rect,
        (k p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (k p ∈ τ '' aht.arn 1 ↔ p.1 = 0 ∨ p.1 = 1)) ∧
      (∀ t ∈ I, k (0,t) = τ (aIu j
        ((1-t)*M.bVh+t*M.bVi,-1))) ∧
      (∀ t ∈ I, k (1,t) = τ (aIu j
        ((1-t)*M.bVh+t*M.bVi,1))) := by
  obtain ⟨g,hg,hgi,himage,fq,o9,hinner,abH,mo,hleft,hright,_⟩ :=
    M.aci8 hc hci
  have d0v : BijOn g Rect M.carrier :=
    ⟨fun x hx => himage.subset (mem_image_of_mem g hx),hgi,fun _ hx => himage.symm.subset hx⟩
  obtain ⟨hk,ndA,hkQ,aRx⟩ :=
    M.aci9 hf hfi hg d0v fq
  have aqU := acja M j hτ hpre aer aBq d0v
    o9 hinner abH mo
  have htime (t : ℝ) (ht : t ∈ I) : (1-t)*M.bVh+t*M.bVi ∈ I := by
    rcases M.gYV with h|h
    · simpa only [h.1,h.2,mul_zero,mul_one,zero_add] using ht
    · simp only [h.1,h.2,mul_zero,mul_one,add_zero,mem_Icc] at *
      constructor <;> linarith [ht.1,ht.2]
  refine ⟨f ∘ g,hk,ndA,hkQ,aRx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [image_comp,himage]
  · rw [image_comp,fq]
  · rw [image_comp,o9]
  · rw [image_comp,hinner]
  · rw [image_comp,abH]
  · rw [image_comp,mo]
  · exact fun p hp => ⟨(aqU p hp).1,(aqU p hp).2.1⟩
  · intro t ht
    change f (g (0,t)) = _
    rw [hleft t ht]
    exact aer _ ⟨htime t ht,by norm_num⟩
  · intro t ht
    change f (g (1,t)) = _
    rw [hright t ht]
    exact aer _ ⟨htime t ht,by norm_num⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def z81 :
    PartialDiffeomorph CylModel CylModel e8 e8 ∞ where
  toFun z := (z.1, Real.exp z.2 - 1)
  invFun z := (z.1, Real.log (1 + z.2))
  source := univ
  target := univ ×ˢ Ioi (-1 : ℝ)
  map_source' := by
    intro z _
    refine ⟨mem_univ _, ?_⟩
    change (-1 : ℝ) < Real.exp z.2 - 1
    linarith [Real.exp_pos z.2]
  map_target' := fun _ _ => mem_univ _
  left_inv' := by
    intro z _
    apply Prod.ext
    · rfl
    change Real.log (1 + (Real.exp z.2 - 1)) = z.2
    rw [show 1 + (Real.exp z.2 - 1) = Real.exp z.2 by ring, Real.log_exp]
  right_inv' := by
    intro z hz
    apply Prod.ext
    · rfl
    change Real.exp (Real.log (1 + z.2)) - 1 = z.2
    have hz' : (-1 : ℝ) < z.2 := hz.2
    rw [Real.exp_log (by linarith)]
    ring
  open_source := isOpen_univ
  open_target := isOpen_univ.prod isOpen_Ioi
  contMDiffOn_toFun :=
    (contMDiff_fst.prodMk
      ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).sub contMDiff_const)).contMDiffOn
  contMDiffOn_invFun := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_fst.prodMk
    have hz' : (-1 : ℝ) < z.2 := hz.2
    exact (Real.contDiffAt_log.mpr (by linarith)).contMDiffAt.comp z
      (contMDiff_const.add contMDiff_snd).contMDiffAt
theorem z82
    {A : l5.{u}}
    (b : Qa cZ A.carrier)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hb : Qd (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qd (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (c : PartialDiffeomorph CylModel (𝓡 3) e8 A.carrier ∞)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1)
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ →
      c (q, t) ∉ b '' Metric.closedBall 0 1) :
    ∃ (r : ℝ) (a : Qa cZ A.carrier),
      0 < r ∧ r < 1 / 2 ∧ Metric.closedBall 0 1 ⊆ a.source ∧
      a.target = b.target ∧
      Qd (𝓡 3) (𝓡 3) ∞ a a.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ a.symm a.target ∧
      a '' Metric.closedBall 0 1 = b '' Metric.closedBall 0 1 ∧
      ∀ (z : aZ) (s : ℝ), |s| < r →
        (1 + s) • z.val ∈ a.source ∧ a ((1 + s) • z.val) = c (z, s) := by
  have hcont : Continuous (fun t : ℝ => Real.exp t - 1) :=
    Real.continuous_exp.sub continuous_const
  have cGG : (fun t : ℝ => Real.exp t - 1) ⁻¹' Ioo (-δ) δ ∈ 𝓝 0 :=
    hcont.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simpa using (show -δ < 0 ∧ 0 < δ from
        ⟨neg_lt_zero.mpr hδ, hδ⟩)))
  obtain ⟨γ, hγ, qFE⟩ := Metric.mem_nhds_iff.mp cGG
  let d := z81.trans c
  have a8z : univ ×ˢ Ioo (-γ) γ ⊆ d.source := by
    intro z hz
    refine ⟨mem_univ _, hsource ?_⟩
    have aYy : z.2 ∈ Metric.ball (0 : ℝ) γ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (abs_lt.mpr hz.2)
    exact ⟨mem_univ _, qFE aYy⟩
  have z83 (z : aZ) : d (z, 0) = c (z, 0) := by
    change c (z, Real.exp 0 - 1) = c (z, 0)
    rw [Real.exp_zero, sub_self]
  have bV4 : d '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1 := by
    rw [← hzero]
    apply image_congr
    rintro ⟨z, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst s
    exact z83 z
  have qFF (z : aZ) (t : ℝ) (ht : 0 < t) (htγ : t < γ) :
      d (z, t) ∉ b '' Metric.closedBall 0 1 := by
    apply mo
    · have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      linarith
    · have bxE : t ∈ Metric.ball (0 : ℝ) γ := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htγ
      exact (qFE bxE).2
  obtain ⟨η, a, hη, _, has, hat, ha, hai, hab, hmatch⟩ :=
    Poincare.qB3 b hbs hb hbi
      d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun
      hγ a8z bV4 qFF
  have hlog : ContinuousAt (fun s : ℝ => Real.log (1 + s)) 0 :=
    (Real.continuousAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp
      (continuous_const.add continuous_id).continuousAt
  have z84 : {s : ℝ | |Real.log (1 + s)| < η} ∈ 𝓝 0 :=
    hlog.abs.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using hη))
  obtain ⟨r₀, hr₀, z85⟩ := Metric.mem_nhds_iff.mp z84
  let r := min r₀ (1 / 4)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  refine ⟨r, a, hr, (min_le_right _ _).trans_lt (by norm_num), has, hat,
    ha, hai, hab, ?_⟩
  intro z s hs
  have fFn : |s| < 1 / 4 := hs.trans_le (min_le_right _ _)
  have agR : 0 < 1 + s := by linarith [neg_le_abs s]
  have dzG : s ∈ Metric.ball (0 : ℝ) r₀ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (hs.trans_le (min_le_left _ _))
  have z86 : |Real.log (1 + s)| < η := z85 dzG
  have h := hmatch (z, Real.log (1 + s)) z86
  change Real.exp (Real.log (1 + s)) • z.val ∈ a.source ∧
    a (Real.exp (Real.log (1 + s)) • z.val) = d (z, Real.log (1 + s)) at h
  have he : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log agR
  refine ⟨by simpa only [he] using h.1, ?_⟩
  calc
    a ((1 + s) • z.val) = d (z, Real.log (1 + s)) := by
      simpa only [he] using h.2
    _ = c (z, s) := by
      change c (z, Real.exp (Real.log (1 + s)) - 1) = c (z, s)
      rw [he]
      congr 2
      ring
theorem qFG
    {A : l5.{u}}
    (b : Qa cZ A.carrier)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hb : Qd (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qd (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (c : Qa e8 A.carrier)
    (hc : Qd CylModel (𝓡 3) ∞ c c.source)
    (hci : Qd (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1)
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ →
      c (q, t) ∉ b '' Metric.closedBall 0 1) :
    ∃ (r : ℝ) (D : ahm A),
      0 < r ∧ r < 1 / 2 ∧ D.closedBall = b '' Metric.closedBall 0 1 ∧
      D.map '' Metric.ball 0 2 ⊆ b.target ∧
      ∀ (z : aZ) (s : ℝ), |s| < r →
        D.map ((1 + s) • z.val) = c (z, s) := by
  let j : PartialDiffeomorph CylModel (𝓡 3) e8 A.carrier ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := hc
    contMDiffOn_invFun := hci }
  obtain ⟨r, a, hr, a9N, has, hat, ha, hai, hab, hmatch⟩ :=
    z82 b hbs hb hbi j
      hδ hsource hzero mo
  obtain ⟨s, D, hs, _, hD, hDt, ads⟩ :=
    z87 a ha hai has
  refine ⟨min r s, D, lt_min hr hs, (min_le_left _ _).trans_lt a9N,
    hD.trans hab, hat ▸ hDt, ?_⟩
  intro z t ht
  rw [ads z t (ht.trans_le (min_le_right _ _))]
  exact (hmatch z t (ht.trans_le (min_le_left _ _))).2
end PoincareMT.M38
end
