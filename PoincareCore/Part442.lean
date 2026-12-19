/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part439
import PoincareCore.Part440
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => Diffeomorph
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => EuclideanSpace
local notation:max "Qj" => IsCoveringMap
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.ac7g :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qh (Qi ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qe M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (N : d9 g),
      (∃ P ∈ H.vP, N.btt P) →
      N.epsilon = H.epsilon → N.center ∈ H.X → N.bAz →
      Disjoint H.X
        (closure (N.region (-H.epsilon⁻¹) (-(99 * H.epsilon⁻¹ / 100)))) →
      ∃ (b : ℤ) (D : aaz g H.epsilon),
        0 ≤ b ∧ D.shape = ae6.finite 0 b ∧
        D.axq = H.vP ∧ D.b9 0 = N ∧
        (∀ i ∈ D.shape.active, (D.b9 i).center ∈ H.X) ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          closure ((D.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
              (D.b9 (i + 1)).carrier ∧
            closure ((D.b9 (i + 1)).region
                (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          (D.b9 (i + 1)).center ∈
              closure ((D.b9 i).region 0 H.epsilon⁻¹) ∧
            (D.b9 (i + 1)).center ∉
              (⋃ j ∈ Icc (0 : ℤ) i, (D.b9 j).carrier)) ∧
        ((H.X ⊆ ⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∨
          ∃ R ∈ H.vP,
            R.epsilon = H.epsilon ∧ R.center ∈ H.X ∧
            R.center ∈ closure ((D.b9 b).region 0 H.epsilon⁻¹) ∧
            R.center ∉ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            ∀ c ∈ Ioo (-H.epsilon⁻¹) 0,
              ¬ Disjoint R.carrier (N.region (-H.epsilon⁻¹) c)) := by
  obtain ⟨ef, hfp, nm4, nm5⟩ :=
    aaz.kwl.{u}
  obtain ⟨ei, hip, _, nm6⟩ :=
    aaz.rOW.{u}
  refine ⟨min ef ei, lt_min hfp hip, (min_le_left _ _).trans nm4, ?_⟩
  intro M _ _ _ _ _ _ g H he N hNS heN hNX hnon auI
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  rcases le_min_iff.mp he with ⟨hef, hei⟩
  let L : ℝ := H.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  let cut : ℝ := -(99 * L / 100)
  let K : Set M := N.cO '' (univ ×ˢ Icc cut (0 : ℝ))
  have j8 : -L < cut ∧ cut < 0 := by
    dsimp only [cut]
    constructor <;> linarith
  have hK : Qf K := by
    apply N.aOz
    · simpa only [heN] using j8.1
    · simpa only [heN] using hL
  have hKN : K ⊆ N.carrier := by
    rintro x ⟨z, hz, rfl⟩
    apply N.acj
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa only [heN] using j8.1.trans_le hz.2.1
    · simpa only [heN] using hz.2.2.trans_lt hL
  have hsplit : N.region (-L) 0 ⊆ N.region (-L) cut ∪ K := by
    intro x hx
    by_cases hs : (N.dD x).2 < cut
    · exact Or.inl ⟨hx.1, hx.2.1, hs⟩
    · refine Or.inr ⟨N.dD x, ⟨mem_univ _, not_lt.mp hs, hx.2.2.le⟩, ?_⟩
      exact N.an7 hx.1
  have hclosure : closure (N.region (-L) 0) ⊆ closure (N.region (-L) cut) ∪ K := by
    simpa only [closure_union, hK.isClosed.closure_eq] using closure_mono hsplit
  have ac7m {x : M} (hx : x ∈ H.X) (hout : x ∉ N.carrier) :
      x ∉ closure (N.region (-L) 0) := by
    intro hc
    rcases hclosure hc with ht | hk
    · exact Set.disjoint_left.mp auI hx ht
    · exact hout (hKN hk)
  let U (C : aaz g H.epsilon) : Set M :=
    ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let fzB (C : aaz g H.epsilon) : Prop :=
    ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      closure ((C.b9 i).region (L / 2) L) ⊆ (C.b9 (i + 1)).carrier ∧
        closure ((C.b9 (i + 1)).region (-L) (-L / 2)) ⊆ (C.b9 i).carrier
  let History (C : aaz g H.epsilon) : Prop :=
    ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      (C.b9 (i + 1)).center ∈ closure ((C.b9 i).region 0 L) ∧
        (C.b9 (i + 1)).center ∉ (⋃ j ∈ Icc (0 : ℤ) i, (C.b9 j).carrier)
  let Good (b : ℤ) (C : aaz g H.epsilon) : Prop :=
    0 ≤ b ∧ C.shape = ae6.finite 0 b ∧ C.axq = H.vP ∧
      C.b9 0 = N ∧ (∀ i ∈ C.shape.active, (C.b9 i).center ∈ H.X) ∧
      fzB C ∧ History C
  let Stop (b : ℤ) (C : aaz g H.epsilon) : Prop :=
    (H.X ⊆ U C) ∨
      ∃ R ∈ H.vP, R.epsilon = H.epsilon ∧ R.center ∈ H.X ∧
        R.center ∈ closure ((C.b9 b).region 0 L) ∧ R.center ∉ U C ∧
        ∀ c ∈ Ioo (-L) 0, ¬ Disjoint R.carrier (N.region (-L) c)
  by_contra hno
  have nm7 (b : ℤ) (C : aaz g H.epsilon)
      (hg : Good b C) : ¬ Stop b C := by
    intro hs
    rcases hg with ⟨hb, hshape, hsource, hstart, akf, aG2, ddr⟩
    exact hno ⟨b, C, hb, hshape, hsource, hstart, akf, aG2, ddr, hs⟩
  have hnext (b : ℤ) (C : aaz g H.epsilon) (hg : Good b C) :
      ∃ D : aaz g H.epsilon,
        Good (b + 1) D ∧ C.shape.active ⊆ D.shape.active ∧
          ∀ i ∈ C.shape.active, D.b9 i = C.b9 i := by
    have hstop := nm7 b C hg
    rcases hg with ⟨hb0, hshape, hsource, hstart, akf, aG2, ddr⟩
    have active (i : ℤ) : i ∈ C.shape.active ↔ 0 ≤ i ∧ i ≤ b := by
      rw [hshape]
      rfl
    have hb := (active b).mpr ⟨hb0, le_rfl⟩
    have hzero := (active 0).mpr ⟨le_rfl, hb0⟩
    have nZ : (H.X ∩ U C).Nonempty := by
      refine ⟨N.center, hNX, mem_iUnion₂.mpr ⟨0, hzero, ?_⟩⟩
      rw [hstart]
      exact N.abQ N.aay
    obtain ⟨R, hRC, heR, hRX, cjI, cW⟩ :=
      aaz.rOX
        H C hshape aG2 hsource nZ (fun h => hstop (Or.inl h))
    have hRH : R ∈ H.vP := hsource ▸ hRC
    have aja : R.center ∈ closure ((C.b9 b).region 0 L) := by
      rcases cW with hneg | hpos
      · rw [hstart] at hneg
        apply False.elim
        apply ac7m hRX _ hneg
        intro hx
        exact cjI (mem_iUnion₂.mpr ⟨0, hzero, hstart.symm ▸ hx⟩)
      · exact hpos
    rcases nm5 C hshape hef R hRC heR aja cjI with hext | hret
    · obtain ⟨Q, D, _hchoice, bOz, fzC, cGA, fzD, hq1, hq2⟩ := hext
      have hQc : Q.center = R.center := bOz.2.2.1
      have hnew : D.b9 (b + 1) = Q := by rw [fzD, Function.update_self]
      have hold (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
        have hhi := ((active i).mp hi).2
        rw [fzD, Function.update_of_ne (show i ≠ b + 1 by omega)]
      have g0N (i : ℤ) : i ∈ D.shape.active ↔ 0 ≤ i ∧ i ≤ b + 1 := by
        rw [fzC]
        rfl
      have i5j : ∀ i ∈ D.shape.active, (D.b9 i).center ∈ H.X := by
        intro i hi
        have hbounds := (g0N i).mp hi
        by_cases dKI : i = b + 1
        · rw [dKI, hnew, hQc]
          exact hRX
        · have hio := (active i).mpr ⟨hbounds.1, by omega⟩
          rw [hold i hio]
          exact akf i hio
      have eFa : fzB D := by
        intro i hi hi1
        have hbi := (g0N i).mp hi
        have nm8 := (g0N (i + 1)).mp hi1
        by_cases hib : i = b
        · rw [hib, hnew, hold b hb]
          exact ⟨hq1, hq2⟩
        · have hio := (active i).mpr ⟨hbi.1, by omega⟩
          have aOy := (active (i + 1)).mpr ⟨nm8.1, by omega⟩
          rw [hold i hio, hold (i + 1) aOy]
          exact aG2 i hio aOy
      have ac7n : History D := by
        intro i hi hi1
        have hbi := (g0N i).mp hi
        have nm8 := (g0N (i + 1)).mp hi1
        by_cases hib : i = b
        · subst i
          rw [hnew, hold b hb, hQc]
          refine ⟨aja, ?_⟩
          intro hx
          obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx
          have hjo := (active j).mpr hj
          rw [hold j hjo] at hjx
          exact cjI (mem_iUnion₂.mpr ⟨j, hjo, hjx⟩)
        · have hio := (active i).mpr ⟨hbi.1, by omega⟩
          have aOy := (active (i + 1)).mpr ⟨nm8.1, by omega⟩
          rw [hold i hio, hold (i + 1) aOy]
          refine ⟨(ddr i hio aOy).1, ?_⟩
          intro hx
          apply (ddr i hio aOy).2
          obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx
          have hjo := (active j).mpr ⟨hj.1, hj.2.trans ((active i).mp hio).2⟩
          exact mem_iUnion₂.mpr ⟨j, hj, (hold j hjo) ▸ hjx⟩
      refine ⟨D, ⟨by omega, fzC, cGA.trans hsource,
        (hold 0 hzero).trans hstart, i5j, eFa, ac7n⟩, ?_, hold⟩
      intro i hi
      have hbi := (active i).mp hi
      exact (g0N i).mpr ⟨hbi.1, by omega⟩
    · apply False.elim
      apply hstop
      refine Or.inr ⟨R, hRH, heR, hRX, aja, cjI, ?_⟩
      simpa only [hstart] using hret
  have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
      (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
    change 0 ≤ i ∧ i ≤ 0 at hi
    change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
    omega
  let C0 : aaz g H.epsilon := {
    shape := .finite 0 0
    b9 := fun _ => N
    axq := H.vP
    selected := fun _ _ => hNS
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => heN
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
  have hC0 : Good 0 C0 :=
    ⟨le_rfl, rfl, rfl, rfl, fun _ _ => hNX,
      fun _ hi hi1 => (af9 hi hi1).elim,
      fun _ hi hi1 => (af9 hi hi1).elim⟩
  let State := {s : ℤ × aaz g H.epsilon // Good s.1 s.2}
  let Step (s t : State) : Prop :=
    t.1.1 = s.1.1 + 1 ∧ s.1.2.shape.active ⊆ t.1.2.shape.active ∧
      ∀ i ∈ s.1.2.shape.active, t.1.2.b9 i = s.1.2.b9 i
  have aeV (s : State) : ∃ t : State, Step s t := by
    obtain ⟨D, hg, hsub, alI⟩ := hnext s.1.1 s.1.2 s.2
    exact ⟨⟨(s.1.1 + 1, D), hg⟩, rfl, hsub, alI⟩
  choose step hstep using aeV
  let seed : State := ⟨(0, C0), hC0⟩
  let seq : ℕ → State := fun n => step^[n] seed
  have hsucc (n : ℕ) : seq (n + 1) = step (seq n) :=
    Function.iterate_succ_apply' step n seed
  have hseq (n : ℕ) : Step (seq n) (seq (n + 1)) := by
    rw [hsucc]
    exact hstep (seq n)
  let b : ℕ → ℤ := fun n => (seq n).1.1
  let C : ℕ → aaz g H.epsilon := fun n => (seq n).1.2
  have good (n : ℕ) : Good (b n) (C n) := (seq n).2
  have shape (n : ℕ) : (C n).shape = ae6.finite 0 (b n) := (good n).2.1
  have source (n : ℕ) : (C n).axq = H.vP := (good n).2.2.1
  have zero (n : ℕ) : (0 : ℤ) ∈ (C n).shape.active := by
    rw [shape n]
    exact ⟨le_rfl, (good n).1⟩
  have endpoint (n : ℕ) : b n = (n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs : b (n + 1) = b n + 1 := (hseq n).1
      simpa only [Int.natCast_succ, ih] using hs
  have mono : Monotone (fun n => (C n).shape.active) :=
    monotone_nat_of_le_succ (fun n => (hseq n).2.1)
  obtain ⟨D, aaD, _hsource, ach⟩ :=
    aaz.jBH C (fun _ => 0) b shape
      (fun n => (hseq n).2.1) (fun n => (hseq n).2.2)
      (fun n => (source n).trans (source 0).symm)
  have yI : D.shape.active = Ici (0 : ℤ) := by
    rw [aaD]
    ext i
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := mem_iUnion.mp hi
      change 0 ≤ i
      exact
        (show 0 ≤ i ∧ i ≤ b n by
          simpa only [shape n, ae6.active, mem_Icc] using hn).1
    · intro hi
      refine mem_iUnion.mpr ⟨i.toNat, ?_⟩
      rw [shape, endpoint]
      exact ⟨hi, (Int.toNat_of_nonneg hi).ge⟩
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [yI]
    exact (show (0 : ℤ) ≤ 0 from le_rfl)
  have hstart : D.b9 0 = N := (ach 0 0 (zero 0)).trans (good 0).2.2.2.1
  have common {i j : ℤ} (hi : i ∈ D.shape.active) (hj : j ∈ D.shape.active) :
      ∃ n, i ∈ (C n).shape.active ∧ j ∈ (C n).shape.active := by
    rw [aaD] at hi hj
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    obtain ⟨m, hm⟩ := mem_iUnion.mp hj
    exact ⟨max n m, mono (Nat.le_max_left _ _) hn, mono (Nat.le_max_right _ _) hm⟩
  have eFa : fzB D := by
    intro i hi hi1
    obtain ⟨n, hn, hn1⟩ := common hi hi1
    rw [ach n i hn, ach n (i + 1) hn1]
    exact (good n).2.2.2.2.2.1 i hn hn1
  have bcq (i : ℤ) (hi : i ∈ D.shape.active)
      (hi1 : i + 1 ∈ D.shape.active) :
      (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 L) ∧
        (D.b9 (i + 1)).center ∉ (D.b9 i).carrier := by
    obtain ⟨n, hn, hn1⟩ := common hi hi1
    rw [ach n i hn, ach n (i + 1) hn1]
    have hist := (good n).2.2.2.2.2.2 i hn hn1
    refine ⟨hist.1, ?_⟩
    intro hx
    apply hist.2
    have hi0 : 0 ≤ i := by
      have hiI : 0 ≤ i ∧ i ≤ b n := by
        simpa only [shape n, ae6.active, mem_Icc] using hn
      exact hiI.1
    exact mem_iUnion₂.mpr ⟨i, ⟨hi0, le_rfl⟩, hx⟩
  have hsub : (ae6.forward 0).active ⊆ D.shape.active := by
    rw [yI]
    exact subset_rfl
  let E : aaz g H.epsilon := {
    shape := .forward 0
    b9 := D.b9
    axq := D.axq
    selected := fun i hi => D.selected i (hsub hi)
    aBj := ⟨0, show (0 : ℤ) ≤ 0 from le_rfl⟩
    aaX := fun i hi => D.aaX i (hsub hi)
    boJ := fun i hi j hj hij => D.boJ (hsub hi) (hsub hj) hij
    aX5 := fun i hi hi1 => D.aX5 i (hsub hi) (hsub hi1)
    aBY := fun i hi hi1 =>
      D.aBY i (hsub hi) (hsub hi1)
    aGi := fun i hi hi1 =>
      D.aGi i (hsub hi) (hsub hi1)
    bcp := fun i hi j hj hij =>
      D.bcp i (hsub hi) j (hsub hj) hij
    bkI := fun i hi hi1 =>
      D.bkI i (hsub hi) (hsub hi1) }
  have hone : (1 : ℤ) ∈ D.shape.active := yI.symm ▸ (by norm_num : (1 : ℤ) ∈ Ici 0)
  have sep := nm6 E 0 rfl hei (eFa 0 hzero hone)
    (fun i hi hi1 => Or.inl (bcq i (hsub hi) (hsub hi1)))
  change (D.b9 0).IsSeparating at sep
  rw [hstart] at sep
  exact sep.2 hnon
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT
theorem aaz.adbM :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ (R : d9 g), R.epsilon = epsilon →
      ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
      let S : Set M := range (fun q : aZ => R.cO (q, s))
      S ⊆ U →
      ∃ P : OpenPartialHomeomorph M e8,
        P.source = U ∧ P.target = univ ×ˢ Ioo (-1 : ℝ) 1 ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target ∧
        P '' S = univ ×ˢ ({0} : Set ℝ) := by
  classical
  have aC5
      (ell upper : aZ → ℝ)
      (hell : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell)
      (j4 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper)
      (hl : ∀ q, ell q < 0) (hu : ∀ q, 0 < upper q) :
      ∃ T : OpenPartialHomeomorph e8 e8,
        T.source = {z | ell z.1 < z.2 ∧ z.2 < upper z.1} ∧
        T.target = univ ×ˢ Ioo (-1 : ℝ) 1 ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ∞ T T.source ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ∞ T.symm T.target ∧
        (∀ q : aZ, T (q, 0) = (q, 0)) := by
    let V : Set e8 := {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    let W : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 1
    let d : e8 → ℝ := fun z =>
      (upper z.1 + ell z.1) * z.2 - 2 * ell z.1 * upper z.1
    let j : e8 → ℝ := fun z =>
      (upper z.1 - ell z.1) - (upper z.1 + ell z.1) * z.2
    let F : e8 → e8 := fun z =>
      (z.1, (upper z.1 - ell z.1) * z.2 / d z)
    let G : e8 → e8 := fun z =>
      (z.1, -2 * ell z.1 * upper z.1 * z.2 / j z)
    have hw (q : aZ) : 0 < upper q - ell q :=
      sub_pos.mpr ((hl q).trans (hu q))
    have hd (z : e8) (hz : z ∈ V) : 0 < d z := by
      have h1 := mul_pos (sub_pos.mpr hz.2) (neg_pos.mpr (hl z.1))
      have h2 := mul_pos (sub_pos.mpr hz.1) (hu z.1)
      dsimp only [d]
      nlinarith only [h1, h2]
    have hj (z : e8) (hz : z ∈ W) : 0 < j z := by
      have h1 := mul_pos (show 0 < 1 + z.2 by linarith only [hz.2.1])
        (neg_pos.mpr (hl z.1))
      have h2 := mul_pos (sub_pos.mpr hz.2.2) (hu z.1)
      dsimp only [j]
      nlinarith only [h1, h2]
    have hFmem : MapsTo F V W := by
      intro z hz
      refine ⟨mem_univ _, ?_, ?_⟩
      · change -1 < (upper z.1 - ell z.1) * z.2 / d z
        apply (lt_div_iff₀ (hd z hz)).mpr
        have h := mul_pos (hu z.1) (sub_pos.mpr hz.1)
        dsimp only [d]
        nlinarith only [h]
      · change (upper z.1 - ell z.1) * z.2 / d z < 1
        apply (div_lt_iff₀ (hd z hz)).mpr
        have h := mul_pos (neg_pos.mpr (hl z.1)) (sub_pos.mpr hz.2)
        dsimp only [d]
        nlinarith only [h]
    have a7G : MapsTo G W V := by
      intro z hz
      constructor
      · change ell z.1 < -2 * ell z.1 * upper z.1 * z.2 / j z
        apply (lt_div_iff₀ (hj z hz)).mpr
        have h := mul_pos (mul_pos (neg_pos.mpr (hl z.1)) (hw z.1))
          (show 0 < z.2 + 1 by linarith only [hz.2.1])
        dsimp only [j]
        nlinarith only [h]
      · change -2 * ell z.1 * upper z.1 * z.2 / j z < upper z.1
        apply (div_lt_iff₀ (hj z hz)).mpr
        have h := mul_pos (mul_pos (hu z.1) (hw z.1)) (sub_pos.mpr hz.2.2)
        dsimp only [j]
        nlinarith only [h]
    have hGF (z : e8) (hz : z ∈ V) : G (F z) = z := by
      refine Prod.ext (by rfl) ?_
      change -2 * ell z.1 * upper z.1 * ((upper z.1 - ell z.1) * z.2 / d z) /
        ((upper z.1 - ell z.1) -
          (upper z.1 + ell z.1) * ((upper z.1 - ell z.1) * z.2 / d z)) = z.2
      have hden : (upper z.1 - ell z.1) -
          (upper z.1 + ell z.1) * ((upper z.1 - ell z.1) * z.2 / d z) ≠ 0 :=
        (hj (F z) (hFmem hz)).ne'
      apply (div_eq_iff hden).mpr
      field_simp [(hd z hz).ne']
      dsimp only [d]
      ring
    have hFG (z : e8) (hz : z ∈ W) : F (G z) = z := by
      refine Prod.ext (by rfl) ?_
      change (upper z.1 - ell z.1) * (-2 * ell z.1 * upper z.1 * z.2 / j z) /
        ((upper z.1 + ell z.1) * (-2 * ell z.1 * upper z.1 * z.2 / j z) -
          2 * ell z.1 * upper z.1) = z.2
      have hden : (upper z.1 + ell z.1) * (-2 * ell z.1 * upper z.1 * z.2 / j z) -
          2 * ell z.1 * upper z.1 ≠ 0 := (hd (G z) (a7G hz)).ne'
      apply (div_eq_iff hden).mpr
      field_simp [(hj z hz).ne']
      dsimp only [j]
      ring
    have hdc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ d :=
      (((j4.comp contMDiff_fst).add (hell.comp contMDiff_fst)).mul
        contMDiff_snd).sub
        ((contMDiff_const.mul (hell.comp contMDiff_fst)).mul
          (j4.comp contMDiff_fst))
    have hjc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ j :=
      ((j4.comp contMDiff_fst).sub (hell.comp contMDiff_fst)).sub
        (((j4.comp contMDiff_fst).add (hell.comp contMDiff_fst)).mul
          contMDiff_snd)
    have hFc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ F V :=
      contMDiff_fst.contMDiffOn.prodMk
        ((((j4.comp contMDiff_fst).sub (hell.comp contMDiff_fst)).mul
          contMDiff_snd).contMDiffOn.div₀ hdc.contMDiffOn (fun z hz => (hd z hz).ne'))
    have hGc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G W :=
      contMDiff_fst.contMDiffOn.prodMk
        ((((contMDiff_const.mul (hell.comp contMDiff_fst)).mul
          (j4.comp contMDiff_fst)).mul contMDiff_snd).contMDiffOn.div₀
          hjc.contMDiffOn (fun z hz => (hj z hz).ne'))
    let T : OpenPartialHomeomorph e8 e8 := {
      toFun := F
      invFun := G
      source := V
      target := W
      map_source' := hFmem
      map_target' := a7G
      left_inv' := hGF
      right_inv' := hFG
      open_source := (isOpen_lt (hell.continuous.comp continuous_fst)
        continuous_snd).inter (isOpen_lt continuous_snd
          (j4.continuous.comp continuous_fst))
      open_target := isOpen_univ.prod isOpen_Ioo
      continuousOn_toFun := hFc.continuousOn
      continuousOn_invFun := hGc.continuousOn }
    refine ⟨T, rfl, rfl, hFc, hGc, ?_⟩
    intro q
    refine Prod.ext (by rfl) ?_
    change (upper q - ell q) * 0 / d (q, 0) = 0
    simp only [mul_zero, zero_div]
  obtain ⟨ec, hec, hcc, lC⟩ :=
    aaz.i5o.{u}
  obtain ⟨et, het, _, aIF⟩ := aaz.oQo.{u}
  obtain ⟨es, hes, _, jg⟩ :=
    d9.b1i.{u} (α := 1) (by norm_num)
  obtain ⟨eg, heg, _, r7⟩ := d9.dRi.{u}
  obtain ⟨er, her, _, cmf⟩ :=
    d9.i6K.{u}
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B0 := mul_pos (Real.sqrt_pos.2 (by norm_num)) (by positivity)
  let e0 := min ec (min et (min es (min eg (min er (1 / (1024 * (B0 + 1)))))))
  refine ⟨e0, lt_min hec (lt_min het (lt_min hes (lt_min heg
    (lt_min her (by positivity))))), (min_le_left _ _).trans hcc, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape oQ hsep R hRe s hs
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L : ℝ := epsilon⁻¹
  let U : Set M := ⋃ j ∈ C.shape.active, (C.b9 j).carrier
  let S : Set M := range (fun q : aZ => R.cO (q, s))
  change S ⊆ U → _
  intro hSU
  obtain ⟨iVj, eAR, hes', rT1, gGK, hnum⟩ :
      epsilon ≤ ec ∧ epsilon ≤ et ∧ epsilon ≤ es ∧ epsilon ≤ eg ∧
        epsilon ≤ er ∧ epsilon ≤ 1 / (1024 * (B0 + 1)) := by
    simpa only [e0, le_min_iff] using oQ
  have aqp : 0 < epsilon := hRe ▸ R.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have aby : 16 * B0 ≤ L / 64 := by
    have hd : 0 < 1024 * (B0 + 1) := by positivity
    have hh := (le_inv_comm₀ aqp hd).mp (by simpa only [one_div] using hnum)
    change 1024 * (B0 + 1) ≤ L at hh
    linarith
  have aaD (j : ℤ) : j ∈ C.shape.active ↔ a ≤ j ∧ j ≤ b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨j, hj⟩ := C.aBj
    exact ((aaD j).mp hj).1.trans ((aaD j).mp hj).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have hNU (j : ℤ) (hj : j ∈ C.shape.active) : (C.b9 j).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨j, hj, hx⟩
  have hconn : IsConnected U := by
    have hfinite (j : ℤ) (haj : a ≤ j) (hjb : j ≤ b) :
        IsConnected (⋃ k ∈ Icc a j, (C.b9 k).carrier) := by
      refine Int.leInduction (m := a) (motive := fun k _ => k ≤ b →
        IsConnected (⋃ l ∈ Icc a k, (C.b9 l).carrier)) ?_ ?_ j haj hjb
      · intro _
        simpa only [Icc_self, biUnion_singleton] using (C.b9 a).aNT
      · intro k hak ih hk
        have hk0 := (aaD k).mpr ⟨hak, by omega⟩
        have hk1 := (aaD (k + 1)).mpr ⟨by omega, hk⟩
        have heq : (⋃ l ∈ Icc a (k + 1), (C.b9 l).carrier) =
            (⋃ l ∈ Icc a k, (C.b9 l).carrier) ∪ (C.b9 (k + 1)).carrier := by
          ext x
          simp only [mem_iUnion, mem_Icc, mem_union]
          constructor
          · rintro ⟨l, hl, hx⟩
            by_cases he : l = k + 1
            · exact Or.inr (he ▸ hx)
            · exact Or.inl ⟨l, ⟨hl.1, by omega⟩, hx⟩
          · rintro (⟨l, hl, hx⟩ | hx)
            · exact ⟨l, ⟨hl.1, by omega⟩, hx⟩
            · exact ⟨k + 1, ⟨by omega, le_rfl⟩, hx⟩
        rw [heq]
        obtain ⟨x, hx, hxn⟩ := C.aX5 k hk0 hk1
        exact (ih (by omega)).union ⟨x, mem_iUnion₂.mpr ⟨k, ⟨hak, le_rfl⟩, hx⟩,
          hxn⟩ (C.b9 (k + 1)).aNT
    simpa only [U, hshape, ae6.active] using hfinite b hab le_rfl
  obtain ⟨H, _, hH, hK, _, ahw, horder⟩ := C.fgI hsep
  have hUK (j : ℤ) (hj : j ∈ C.shape.active) {x : M} (hx : x ∈ U) :
      x ∈ connectedComponent (C.b9 j).center := by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    have hkj : connectedComponent (C.b9 k).center =
        connectedComponent (C.b9 j).center := hK k hk j hj
    exact hkj ▸ (C.b9 k).a86 hxk
  have bu5 (j : ℤ) (hj : j ∈ C.shape.active) {x : M} (hx : x ∈ U)
      (hn : x ∉ (C.b9 j).carrier) : H j x = -L ∨ H j x = L :=
    (hH j hj).2.2.1 x ⟨hUK j hj hx, hn⟩
  have hdom (j : ℤ) (hj : j ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      t ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using ht
  have hpoint (j : ℤ) (hj : j ∈ C.shape.active) (q : aZ)
      {t : ℝ} (ht : t ∈ Ioo (-L) L) : H j ((C.b9 j).cO (q, t)) = t := by
    rw [(hH j hj).2.1 _ ((C.b9 j).acj ⟨mem_univ _, hdom j hj ht⟩),
      (C.b9 j).aon _ (hdom j hj ht)]
  have hunique (j : ℤ) (hj : j ∈ C.shape.active) (G : M → ℝ)
      (hGc : ContinuousOn G U)
      (aWl : ∀ x ∈ (C.b9 j).carrier, G x = ((C.b9 j).dD x).2)
      (anQ : ∀ x ∈ U, x ∉ (C.b9 j).carrier → G x = -L ∨ G x = L) :
      EqOn G (H j) U := by
    have hm : MapsTo (fun x => G x - H j x) U ({-2 * L, 0, 2 * L} : Set ℝ) := by
      intro x hx
      by_cases hn : x ∈ (C.b9 j).carrier
      · simp only [aWl x hn, (hH j hj).2.1 x hn, sub_self, mem_insert_iff,
          mem_singleton_iff, true_or, or_true]
      · rcases anQ x hx hn with hh | hh <;>
          rcases bu5 j hj hx hn with hk | hk <;>
          simp only [hh, hk, mem_insert_iff, mem_singleton_iff] <;> ring_nf <;> tauto
    have hc := hGc.sub (hH j hj).1.continuousOn
    have hcenter := (C.b9 j).abQ (C.b9 j).aay
    intro x hx
    have he := hconn.isPreconnected.constant_of_mapsTo
      (((finite_singleton (2 * L)).insert 0).insert (-2 * L)).isDiscrete
      hc hm hx (hNU j hj hcenter)
    change G x - H j x = G (C.b9 j).center - H j (C.b9 j).center at he
    rw [aWl _ hcenter, (hH j hj).2.1 _ hcenter, sub_self] at he
    exact sub_eq_zero.mp he
  let G0 : M → ℝ := fun x => if x ∈ (C.b9 a).carrier then
    ((C.b9 a).dD x).2 else L
  have hGa := hunique a ha G0 (C.eFl hshape).1
    (fun _ hx => if_pos hx) (fun _ _ hx => Or.inr (if_neg hx))
  have nW {x : M} (hx : x ∈ U) : -L < H a x := by
    rw [← hGa hx]
    exact ((C.eFl hshape).2.1 x hx).1
  have adjn (j : ℤ) (hj : j ∈ C.shape.active) (hn : j + 1 ∈ C.shape.active)
      {x : M} (hx : x ∈ (C.b9 j).carrier) : H (j + 1) x < L / 2 := by
    apply (C.b9 j).aNT.isPreconnected.gt_of_ne
      (hH (j + 1) hn).1.continuousOn _ _ hx
    · intro y hy heq
      by_cases hyn : y ∈ (C.b9 (j + 1)).carrier
      · have hh := (C.aGi j hj hn ⟨hy, hyn⟩).2.2.2
        rw [← (hH (j + 1) hn).2.1 y hyn] at hh
        exact hh.ne heq
      · rcases bu5 (j + 1) hn (hNU j hj hy) hyn with hm | hp <;> linarith
    · let q := ((C.b9 (j + 1)).dD (C.b9 (j + 1)).center).1
      have ht : -(3 * L / 4) ∈ Ioo (-L) L := ⟨by linarith, by linarith⟩
      have hy := (C.b9 (j + 1)).acj (z := (q, -(3 * L / 4)))
        ⟨mem_univ q, hdom _ hn ht⟩
      refine ⟨(C.b9 (j + 1)).cO (q, -(3 * L / 4)),
        (C.aBY j hj hn).2 ⟨hy, ?_⟩, ?_⟩
      · rw [(C.b9 (j + 1)).aon _ (hdom _ hn ht)]
        exact ⟨by linarith, by linarith⟩
      · rw [hpoint _ hn q ht]
        linarith
  have apz {x : M} (hx : x ∈ U) : H b x < L := by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    by_cases he : j = b
    · subst j
      rw [(hH b hb).2.1 _ hxj]
      simpa only [C.aaX b hb] using ((C.b9 b).aa3 x hxj).2.2
    · have hjb : j < b := lt_of_le_of_ne ((aaD j).mp hj).2 he
      have haj := ((aaD j).mp hj).1
      have hn := (aaD (j + 1)).mpr ⟨by omega, by omega⟩
      have ht : 3 * L / 4 ∈ Ioo (-L) L := ⟨by linarith, by linarith⟩
      have hm : x ∈ connectedComponent (C.b9 (j + 1)).center ∩
          (H (j + 1)) ⁻¹' Iio (3 * L / 4) :=
        ⟨hUK _ hn (hNU j hj hxj), by
          change H (j + 1) x < 3 * L / 4
          have hh := adjn j hj hn hxj
          linarith⟩
      rw [← (ahw (j + 1) hn _ ht).1] at hm
      by_cases hlast : j + 1 = b
      · subst b
        have hh := ((ahw _ hn _ ht).1 ▸ hm).2
        change H (j + 1) x < 3 * L / 4 at hh
        linarith
      · have hh := (horder (j + 1) hn b hb (by omega)
          (3 * L / 4) ⟨by linarith, by linarith⟩
          (3 * L / 4) ⟨by linarith, by linarith⟩).1 (subset_closure hm)
        rw [(ahw b hb _ ht).1] at hh
        have hlt : H b x < 3 * L / 4 := hh.2
        linarith
  have hsucc (j : ℤ) (hj : j ∈ C.shape.active) (hn : j + 1 ∈ C.shape.active)
      {x : M} (hx : x ∈ U) (hxn : x ∉ (C.b9 (j + 1)).carrier) :
      H (j + 1) x = if H j x < 3 * L / 4 then -L else L := by
    let G : M → ℝ := fun y => if y ∈ (C.b9 (j + 1)).carrier then
      ((C.b9 (j + 1)).dD y).2
      else if H j y < 3 * L / 4 then -L else L
    have hc := cmf (C.b9 j) (C.b9 (j + 1))
      (by simpa only [C.aaX j hj] using gGK)
      ((C.aaX _ hn).trans (C.aaX _ hj).symm)
      (by simpa only [C.aaX j hj] using (C.aBY j hj hn).1)
      (by simpa only [C.aaX j hj] using C.aGi j hj hn)
      U (hNU j hj) (hNU _ hn) (H j) (hH j hj).1.continuousOn (hH j hj).2.1
      (by simpa only [C.aaX j hj] using fun y hy hn => bu5 j hj hy hn)
    have he := hunique (j + 1) hn G
      (by simpa only [G, L, C.aaX j hj] using hc)
      (fun _ hy => if_pos hy) (by
        intro y _ hy
        simp only [G, if_neg hy]
        split_ifs <;> simp)
    rw [← he hx]
    exact if_neg hxn
  obtain ⟨W, aRb, eO8, _, _, hWU, _⟩ :=
    aIF C eAR hsep (23 * L / 32) (25 * L / 32)
      (by linarith) (by linarith) (by linarith)
  let q0 : aZ := (R.dD R.center).1
  let x0 := R.cO (q0, s)
  have hsR : s ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by simpa only [hRe] using hs
  have d09 := R.acj (z := (q0, s)) ⟨mem_univ q0, hsR⟩
  have jYH : x0 ∈ U := hSU ⟨q0, rfl⟩
  change (⋃ i, W i) = U at hWU
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hWU.symm ▸ jYH)
  have hi : i ∈ C.shape.active := by
    by_contra hn
    simp only [aRb i hn, mem_empty_iff_false] at hxi
  have dac := eO8 i hi ▸ hxi
  have hxiN : x0 ∈ (C.b9 i).carrier := dac.1.1
  have jmR (N N' : d9 g) (heN : N.epsilon = epsilon)
      (fzR : N'.epsilon = epsilon) (hov : (N.carrier ∩ N'.carrier).Nonempty) :
      N'.scale < 2 * N.scale := by
    have hh := (jg N N' (by simpa only [heN] using hes')
      (by simpa only [fzR] using hes') hov).2
    have hp := (abs_lt.mp hh).2
    have hd : N'.scale / N.scale < 2 := by linarith
    exact (div_lt_iff₀ N.iO).mp hd
  have hRi := jmR (C.b9 i) R (C.aaX i hi) hRe ⟨x0, hxiN, d09⟩
  have aE5 (j : ℤ) (hj : j ∈ C.shape.active) (hr : R.scale ≤ 4 * (C.b9 j).scale)
      (q : aZ) : |H j (R.cO (q, s)) - H j x0| ≤ L / 64 := by
    have hy := R.acj (z := (q, s)) ⟨mem_univ q, hsR⟩
    have hd := R.dnD hy d09
    rw [R.aon _ hsR, R.aon _ hsR] at hd
    simp only [sub_self, abs_zero, zero_add, hRe] at hd
    have hp : Real.sqrt (1 + epsilon) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [iVj.trans hcc]⟩
    have hm : 1 / 2 ≤ Real.sqrt (1 - epsilon) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - epsilon by linarith [iVj.trans hcc]),
        Real.sqrt_nonneg (1 - epsilon)]
    have hh := ((hH j hj).2.2.2 (R.cO (q, s)) x0).trans hd
    have hb0 : 0 ≤ R.scale * Real.sqrt (1 + epsilon) * B0 :=
      mul_nonneg (mul_nonneg R.iO.le (Real.sqrt_nonneg _)) hB.le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hb0).mp hh
    have hcoef : R.scale * Real.sqrt (1 + epsilon) ≤
        16 * ((C.b9 j).scale * Real.sqrt (1 - epsilon)) := by
      nlinarith [mul_le_mul_of_nonneg_left hp R.iO.le,
        mul_le_mul_of_nonneg_left hm (C.b9 j).iO.le]
    have hpos : 0 < (C.b9 j).scale * Real.sqrt (1 - epsilon) :=
      mul_pos (C.b9 j).iO (by linarith)
    have hbd := mul_le_mul_of_nonneg_right hcoef hB.le
    have habs : |H j (R.cO (q, s)) - H j x0| ≤ 16 * B0 := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      nlinarith only [hreal, hbd]
    exact habs.trans aby
  have oL (q : aZ) : R.cO (q, s) ∈ (C.b9 i).carrier := by
    let y := R.cO (q, s)
    have hyU : y ∈ U := hSU ⟨q, rfl⟩
    have hiy : H i y < L := by
      by_cases hn : i + 1 ∈ C.shape.active
      · have hh := dac.2
        rw [if_pos hn, (ahw i hi (25 * L / 32) ⟨by linarith, by linarith⟩).1] at hh
        have hbase : H i x0 < 25 * L / 32 := hh.2
        have ho := (abs_le.mp (aE5 i hi (by linarith [(C.b9 i).iO]) q)).2
        change H i y - H i x0 ≤ L / 64 at ho
        linarith
      · have he : i = b := by have hai := (aaD i).mp hi; rw [aaD] at hn; omega
        exact he.symm ▸ apz hyU
    by_contra hyn
    rcases bu5 i hi hyU hyn with hm | hp
    · by_cases hp : i - 1 ∈ C.shape.active
      · have hbase := dac.1.2
        rw [if_pos hp,
          (ahw (i - 1) hp (23 * L / 32) ⟨by linarith, by linarith⟩).2.1] at hbase
        have aYT : 23 * L / 32 < H (i - 1) x0 := hbase.2
        have hnext : i - 1 + 1 = i := by omega
        have hpi := jmR (C.b9 (i - 1)) (C.b9 i) (C.aaX _ hp)
          (C.aaX _ hi) (by
            have hov := C.aX5 _ hp (by simpa only [hnext] using hi)
            simpa only [hnext] using hov)
        have ho := (abs_le.mp (aE5 (i - 1) hp (by linarith) q)).1
        have hpy : L / 2 < H (i - 1) y := by change -(L / 64) ≤ _ at ho; linarith
        by_cases hy : y ∈ (C.b9 (i - 1)).carrier
        · apply hyn
          apply (show (C.b9 (i - 1)).region (L / 2) L ⊆ (C.b9 i).carrier by
            simpa only [hnext] using
              (C.aBY _ hp (by simpa only [hnext] using hi)).1)
          refine ⟨hy, ?_, ?_⟩
          · rwa [← (hH _ hp).2.1 y hy]
          · simpa only [C.aaX _ hp] using ((C.b9 _).aa3 y hy).2.2
        · have hpyL : H (i - 1) y = L := (bu5 _ hp hyU hy).resolve_left (by intro h; linarith)
          have hh := hsucc (i - 1) hp (by simpa only [hnext] using hi)
            hyU (by simpa only [hnext] using hyn)
          rw [hnext, hpyL, if_neg (by linarith)] at hh
          linarith
      · have he : i = a := by have hai := (aaD i).mp hi; rw [aaD] at hp; omega
        have hh := nW hyU
        rw [← he, hm] at hh
        exact lt_irrefl _ hh
    · exact hiy.ne hp
  obtain ⟨h, hhs, cXs, adjr⟩ := (r7 (C.b9 i) R
    (by simpa only [C.aaX i hi] using rT1) (by simpa only [hRe] using rT1)
    s hsR oL).1
  have hhL (q : aZ) : h q ∈ Ioo (-L) L := by
    simpa only [C.aaX i hi] using cXs q
  let d : ℝ := 3 * L / 4
  have hd : d ∈ Ioo (-L) L := ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  have ax8 (Ψ : Diffeomorph (𝓡 3) (𝓡 3) M M ∞)
      (hsupp : ∃ K : Set M, IsCompact K ∧ K ⊆ (C.b9 i).carrier ∧
        ∀ x, x ∉ K → Ψ x = x)
      (himage : Ψ '' S = range (fun q : aZ => (C.b9 i).cO (q, d))) :
      ∃ P : OpenPartialHomeomorph M e8,
        P.source = U ∧ P.target = univ ×ˢ Ioo (-1 : ℝ) 1 ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target ∧
        P '' S = univ ×ˢ ({0} : Set ℝ) := by
    obtain ⟨K, _, hKN, hfix⟩ := hsupp
    have eYo (x : M) (hx : x ∉ U) : Ψ x = x :=
      hfix x (fun h => hx (hNU i hi (hKN h)))
    have hpres (x : M) : Ψ x ∈ U ↔ x ∈ U := by
      constructor
      · intro hx
        by_contra hn
        exact hn (eYo x hn ▸ hx)
      · intro hx
        by_contra hn
        have he := Ψ.injective (eYo (Ψ x) hn)
        exact hn (he.symm ▸ hx)
    obtain ⟨e, F, B, P0, hFi, _, he, _, _, hell, j4, hbounds,
      adjs, nnD, hPc, hPi, hlocal⟩ := lC C hshape iVj i hi
    let a0C : aZ → ℝ := fun q => (F a ((B a).symm q, -L)).2
    let g1o : aZ → ℝ := fun q => (F b ((B b).symm q, L)).2
    have hls : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a0C := by simpa only [hshape] using hell
    have hus : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g1o := by simpa only [hshape] using j4
    have hbd (q : aZ) : a0C q ≤ -L ∧ L ≤ g1o q := by
      simpa only [hshape] using hbounds q
    have hPt : P0.target = {z | a0C z.1 < z.2 ∧ z.2 < g1o z.1} := by
      simpa only [hshape] using nnD
    have heq (q : aZ) : (q, d) ∈ (e i).source := by
      rw [(he i hi).1]
      exact ⟨mem_univ _, hd⟩
    have hPe (q : aZ) : P0 (e i (q, d)) = (q, d) := by
      rw [(hlocal i).1 ((he i hi).2.2.2.2.2.2 q), hFi]
      change (e i).symm (e i (q, d)) = (q, d)
      exact (e i).left_inv (heq q)
    have i5p : range (fun q : aZ => e i (q, d)) =
        range (fun q : aZ => (C.b9 i).cO (q, d)) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        have hx : e i (q, d) ∈ (C.b9 i).carrier := (he i hi).2.1 ▸ (e i).map_source (heq q)
        have ht := (he i hi).2.2.2.2.1 (q, d) (heq q)
        refine ⟨((C.b9 i).dD (e i (q, d))).1, ?_⟩
        have hz : (((C.b9 i).dD (e i (q, d))).1, d) =
            (C.b9 i).dD (e i (q, d)) := Prod.ext rfl ht.symm
        exact (congrArg (C.b9 i).cO hz).trans
          ((C.b9 i).an7 hx)
      · rintro ⟨q, rfl⟩
        let x := (C.b9 i).cO (q, d)
        have hx : x ∈ (e i).target := (he i hi).2.1.symm ▸
          (C.b9 i).acj ⟨mem_univ _, hdom i hi hd⟩
        have hz := (e i).map_target hx
        have ht := (he i hi).2.2.2.2.1 ((e i).symm x) hz
        rw [(e i).right_inv hx, (C.b9 i).aon _ (hdom i hi hd)] at ht
        refine ⟨((e i).symm x).1, ?_⟩
        have hz' : (((e i).symm x).1, d) = (e i).symm x := Prod.ext rfl ht
        exact (congrArg (e i) hz').trans ((e i).right_inv hx)
    have oW : P0 '' range (fun q : aZ =>
        (C.b9 i).cO (q, d)) = univ ×ˢ ({d} : Set ℝ) := by
      rw [← i5p, ← range_comp']
      simp only [hPe]
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨mem_univ _, rfl⟩
      · rintro ⟨_, hz⟩
        exact ⟨z.1, Prod.ext rfl (mem_singleton_iff.mp hz).symm⟩
    let P1 := Ψ.toHomeomorph.toOpenPartialHomeomorph.trans P0
    have hP1s : P1.source = U := by
      ext x
      change (x ∈ univ ∧ Ψ x ∈ P0.source) ↔ x ∈ U
      simp only [mem_univ, true_and, adjs]
      exact hpres x
    have hP1t : P1.target = P0.target := by
      ext z
      change (z ∈ P0.target ∧ P0.symm z ∈ univ) ↔ z ∈ P0.target
      simp only [mem_univ, and_true]
    have hP1c : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P1 P1.source :=
      hPc.comp Ψ.contMDiff.contMDiffOn (fun _ hz => hz.2)
    have iYA : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P1.symm P1.target :=
      Ψ.symm.contMDiff.comp_contMDiffOn (hPi.mono inter_subset_left)
    let T : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞ := {
      toFun := fun z => (z.1, z.2 - d)
      invFun := fun z => (z.1, z.2 + d)
      left_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
    let P2 := P1.transHomeomorph T.toHomeomorph
    have hP2s : P2.source = U := hP1s
    have hP2t : P2.target = {z | a0C z.1 - d < z.2 ∧ z.2 < g1o z.1 - d} := by
      ext z
      change T.symm z ∈ P1.target ↔ _
      rw [hP1t, hPt]
      change (a0C z.1 < z.2 + d ∧ z.2 + d < g1o z.1) ↔ _
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hP2c : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P2 P2.source :=
      T.contMDiff.comp_contMDiffOn hP1c
    have hP2i : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P2.symm P2.target :=
      iYA.comp T.symm.contMDiff.contMDiffOn (fun _ hz => hz)
    obtain ⟨Z, hZs, hZt, hZc, hZi, eKY⟩ := aC5
      (fun q => a0C q - d) (fun q => g1o q - d)
      (hls.sub contMDiff_const) (hus.sub contMDiff_const)
      (fun q => by have hb0 := (hbd q).1; dsimp [d]; linarith)
      (fun q => by have hb0 := (hbd q).2; dsimp [d]; linarith)
    have hmatch : P2.target = Z.source := hP2t.trans hZs.symm
    let P := P2.trans' Z hmatch
    refine ⟨P, hP2s, hZt, hZc.comp hP2c (fun _ hx => hmatch ▸ P2.map_source hx),
      hP2i.comp hZi (fun _ hz => hmatch.symm ▸ Z.map_target hz), ?_⟩
    have adjA : P2 '' S = univ ×ˢ ({0} : Set ℝ) := by
      change (fun x => T (P0 (Ψ x))) '' S = _
      rw [← image_image (⇑T) (fun x => P0 (Ψ x)) S,
        ← image_image (⇑P0) (⇑Ψ) S, himage, oW]
      ext z
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩
        exact ⟨mem_univ _, by change w.2 - d = 0; rw [mem_singleton_iff.mp hw]; ring⟩
      · rintro ⟨_, hz⟩
        refine ⟨(z.1, d), ⟨mem_univ _, rfl⟩, Prod.ext rfl ?_⟩
        change d - d = z.2
        rw [sub_self, mem_singleton_iff.mp hz]
    change (fun x => Z (P2 x)) '' S = _
    rw [← image_image, adjA]
    ext z
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      have hw0 : w = (w.1, 0) := Prod.ext rfl (mem_singleton_iff.mp hw)
      rw [hw0, eKY]
      exact ⟨mem_univ _, rfl⟩
    · rintro ⟨_, hz⟩
      refine ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [eKY]
      exact Prod.ext rfl (mem_singleton_iff.mp hz).symm
  obtain ⟨Ψ, hsupport, aJy⟩ := (C.b9 i).adi3
    h hhs cXs d (hdom i hi hd)
  exact ax8 Ψ hsupport (by simpa only [adjr] using aJy)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem rWz :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qh (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ D : Qd CylModel (𝓡 3) e8 C.aeA ∞,
        ∀ j ∈ C.shape.active, ∀ c ∈ Ioo (-ε⁻¹) ε⁻¹,
        range (fun q : aZ => (D (q, 0) : M)) =
          range (fun q : aZ => (C.b9 j).cO (q, c)) →
        ∃ T : ae2 (C.aeA : Set M),
          ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
            (C.b9 i).lK T.asu := by
  obtain ⟨ε₀, hε₀, cQ, bvO⟩ := adtW.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε D j hj c hc asP
  obtain ⟨E, bqq⟩ := (C.b9 j).etU
  let q₀ := ((C.b9 j).dD (C.b9 j).center).1
  let T : ae2 (C.aeA : Set M) :=
    ae2.dCe C.aeA (E.trans D) q₀
  have agG : T.asu =
      range (fun q : aZ => (C.b9 j).cO (q, c)) := by
    dsimp only [T]
    rw [ae2.fPw, ← asP]
    congr 1
    funext q
    change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
    rw [bqq q]
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  have hpos : 0 < (C.b9 j).epsilon⁻¹ := inv_pos.mpr (C.b9 j).epsilon_pos
  have lsn : at2 (C.aeA : Set M)
      (C.b9 j).lK
      (range (fun q : aZ => (C.b9 j).cO (q, c))) := by
    have h := (C.b9 j).fhK
      (fun _ => 0) (fun _ => c) contMDiff_const contMDiff_const
      (fun _ => ⟨neg_neg_of_pos hpos, hpos⟩) (fun _ => hc')
    rw [(C.b9 j).bkT] at h
    exact h.mono fun x hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  refine ⟨T, ?_⟩
  intro i hi
  rw [agG]
  exact (bvO C hε i hi j hj).trans lsn
variable {M : Type*} [Qa M]
  [Qh (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def rWA (C : aaz g ε) (hε : ε ≤ 1 / 200)
    (T : ae2 (C.aeA : Set M))
    (hT : ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
      (C.b9 i).lK T.asu)
    (X : Set M) (hX : X ⊆ (C.aeA : Set M)) : auu g X where
  epsilon := ε
  epsilon_pos := by
    obtain ⟨i, hi⟩ := C.aBj
    exact C.aaX i hi ▸ (C.b9 i).epsilon_pos
  aBZ := hε
  carrier := C.aeA
  rO := C.aeA.isOpen
  aCA := hX
  chain := C
  aCZ_chain_union := rfl
  cylinder := T
  bTb := hT
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem lE9 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qh (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∃ D : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          e8 C.aeA ∞,
          ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
            range (fun q : aZ => (D (q, 0) : M)) =
              range (fun q : aZ => (C.b9 i).cO (q, c)) := by
  obtain ⟨ε₀, hε₀, bvP, hfinite⟩ :=
    d9.rWT.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape
  classical
  have aaD : C.shape.active = Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    rw [aaD] at hi
    exact hi.1.trans hi.2
  have ha : a ∈ C.shape.active := aaD.symm ▸ ⟨le_rfl, hab⟩
  have hea := C.aaX a ha
  have aqp : 0 < ε := hea ▸ (C.b9 a).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  let xs : List (d9 g) :=
    List.ofFn fun i : Fin n => C.b9 (a + (i.val : ℤ) + 1)
  have hindex (i : Fin (n + 1)) : a + (i.val : ℤ) ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have d8N (i : Fin n) : a + (i.val : ℤ) + 1 ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have hlist : C.b9 a :: xs = List.ofFn (fun i : Fin (n + 1) =>
      C.b9 (a + (i.val : ℤ))) := by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Int.natCast_zero, add_zero, Fin.val_succ,
      Int.natCast_add, Int.natCast_one, ← add_assoc]
    rfl
  have cQ : ∀ N ∈ C.b9 a :: xs, N.epsilon ≤ ε₀ := by
    intro N hN
    rw [hlist] at hN
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
    rw [C.aaX _ (hindex i)]
    exact hε
  have hchain : List.IsChain (fun A B : d9 g =>
      (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
      A.carrier ∩ B.carrier ⊆ A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (C.b9 a :: xs) := by
    rw [hlist, List.isChain_ofFn]
    intro i hi
    have hj : a + (i : ℤ) ∈ C.shape.active := hindex ⟨i, by omega⟩
    have hj' : a + (i : ℤ) + 1 ∈ C.shape.active := by
      rw [aaD]
      constructor <;> omega
    have he := C.aaX _ hj
    have he' := C.aaX _ hj'
    simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc, he, he'] using
      And.intro (C.aBY _ hj hj').2
        (C.aGi _ hj hj')
  let J := (Finset.univ : Finset (Fin n)).image fun i => a + (i.val : ℤ) + 1
  have hJ : ∀ j ∈ J, j ∈ C.shape.active ∧ a < j := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨d8N i, by omega⟩
  let cut := -(3 / 4 : ℝ) * ε⁻¹
  have j8 : cut ∈ Ioo (-ε⁻¹) ε⁻¹ := by dsimp [cut]; constructor <;> linarith
  have eQl : cut < -ε⁻¹ / 2 := by dsimp [cut]; linarith
  obtain ⟨c, hc, kO⟩ := C.fhQ ha J hJ j8.1
  have d8O : c ∈ Ioo (-(C.b9 a).epsilon⁻¹) (C.b9 a).epsilon⁻¹ := by
    rw [hea]
    exact ⟨hc.1, hc.2.trans j8.2⟩
  have bqC : ∀ B ∈ xs,
      Disjoint B.carrier ((C.b9 a).region (-(C.b9 a).epsilon⁻¹) c) := by
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    rw [hea]
    exact kO _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨D, N, s, hN, hs, asP, _, _⟩ := hfinite (C.b9 a) xs cQ c cut d8O
    (by simpa only [hea] using j8) hc.2 (by simpa only [hea] using eQl) hchain bqC
  have hUnion : d9.dd4 (C.b9 a :: xs) = C.aeA := by
    apply SetLike.coe_injective
    rw [d9.pWz]
    ext x
    constructor
    · intro hx
      obtain ⟨N, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hN, hx⟩ := mem_iUnion.mp hx
      rw [hlist] at hN
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
      exact mem_iUnion.mpr ⟨⟨a + (i.val : ℤ), hindex i⟩, hx⟩
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      have hj : a ≤ j.1 ∧ j.1 ≤ b := by simpa only [aaD, mem_Icc] using j.2
      let i : Fin (n + 1) := ⟨(j.1 - a).toNat, by omega⟩
      have heq : a + (i.val : ℤ) = j.1 := by dsimp [i]; omega
      refine mem_iUnion.mpr ⟨C.b9 j.1, mem_iUnion.mpr ⟨?_, hx⟩⟩
      rw [hlist]
      exact List.mem_ofFn.mpr ⟨i, congrArg C.b9 heq⟩
  rw [hlist] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  have hout : ∃ D : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 (d9.dd4 (C.b9 a :: xs)) ∞,
      ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
        range (fun q : aZ => (D (q, 0) : M)) =
          range (fun q : aZ => (C.b9 i).cO (q, c)) := by
    refine ⟨D, a + (i.val : ℤ), hindex i, s, ?_, asP⟩
    simpa only [C.aaX _ (hindex i)] using hs
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem rW7 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qh (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ a : ℤ, C.shape = .forward a →
        ∃ (D : Qd CylModel (𝓡 3) e8 C.aeA ∞)
          (T : Qd CylModel (𝓡 3) e8 (C.b9 a).aeb ∞),
          (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
          (∀ p : e8,
            -(3 / 4 : ℝ) * ε⁻¹ < ((C.b9 a).dD (T p)).2 ↔ 0 < p.2) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) ∧
          (∀ p : e8, ((C.b9 a).dD (T p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (C.b9 a).dD (T p) =
              (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
  obtain ⟨ε₁, hε₁, cQ, iFT⟩ := d9.rW2.{u}
  obtain ⟨ε₂, hε₂, _, abH⟩ := aduO.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep a hshape
  let N : ℕ → d9 g := fun n => C.b9 (a + (n : ℤ))
  have hN0 : N 0 = C.b9 a := by simp only [N, Int.natCast_zero, add_zero]
  have aaD (n : ℕ) : a + (n : ℤ) ∈ C.shape.active := by
    rw [hshape]
    change a ≤ a + (n : ℤ)
    omega
  have ha : a ∈ C.shape.active := by simpa only [Int.natCast_zero, add_zero] using aaD 0
  have heN (n : ℕ) : (N n).epsilon = ε := C.aaX _ (aaD n)
  have aqp : 0 < ε := heN 0 ▸ (N 0).epsilon_pos
  have hi := inv_pos.mpr aqp
  have aY0 (n : ℕ) : (N n).epsilon ≤ ε₁ := by
    rw [heN]
    exact hε.trans (min_le_left _ _)
  have cIU (n : ℕ) : (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
      (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier := by
    rw [heN]
    have hnext : a + (n : ℤ) + 1 ∈ C.shape.active := by
      simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using aaD (n + 1)
    simpa only [N, Int.natCast_add, Int.natCast_one, ← add_assoc] using
      (C.aBY _ (aaD n) hnext).2
  have edh (n : ℕ) : (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
        (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹) ((N (n + 1)).epsilon⁻¹ / 2) := by
    rw [heN n, heN (n + 1)]
    have hnext : a + (n : ℤ) + 1 ∈ C.shape.active := by
      simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using aaD (n + 1)
    simpa only [N, Int.natCast_add, Int.natCast_one, ← add_assoc] using
      C.aGi _ (aaD n) hnext
  have dFE (n : ℕ) : Disjoint (N (n + 1)).carrier
      ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹)) := by
    have h := abH C (hε.trans (min_le_right _ _)) hsep a ha
      (a + ((n + 1 : ℕ) : ℤ)) (aaD (n + 1)) (by omega)
    have h' : Disjoint (N (n + 1)).carrier ((N 0).region (-ε⁻¹) (-ε⁻¹ / 2)) := by
      simpa only [N, Int.natCast_zero, add_zero] using h
    rw [heN 0]
    apply h'.mono_right
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith)⟩
  obtain ⟨F, T, E, htail, kH, alI, hE, _, hF0, hzero, fZR, r, hr, fZS⟩ :=
    iFT N aY0 cIU edh dFE
  have fZT : (⨆ n, (N n).aeb) = C.aeA := by
    apply SetLike.coe_injective
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
      exact mem_iUnion.mpr ⟨⟨a + (n : ℤ), aaD n⟩, hn⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hia : a ≤ i.1 := by simpa only [hshape, ae6.active, mem_Ici] using i.2
      have hieq : a + ((i.1 - a).toNat : ℤ) = i.1 := by omega
      apply Opens.mem_iSup.mpr
      refine ⟨(i.1 - a).toNat, ?_⟩
      change x ∈ (C.b9 (a + ((i.1 - a).toNat : ℤ))).carrier
      rwa [hieq]
  have hUnion : (⨆ n, d9.bpc N n) = C.aeA :=
    (d9.jXz N).trans fZT
  have hconnected : IsConnected (⋃ n, (d9.bpc N n : Set M)) := by
    rw [← Opens.coe_iSup, hUnion]
    exact C.exT
  obtain ⟨D, ca0⟩ := d9.jXA N heN
    (d9.bpc N) (d9.jXB N) hconnected
    F T E htail (fun n p => by simpa only [heN n] using kH n p)
    (fun n => by simpa only [heN n, heN (n + 1)] using edh n) alI hE
  have asP : range (fun q : aZ => (D (q, 0) : M)) =
      range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) := by
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => (F 0 (q, 0) : M)) from funext (fun q => ca0 (q, 0) le_rfl), hzero]
    rw [heN 0, hN0]
  have hout : ∃ (D : Qd CylModel (𝓡 3) e8
      ↥(⨆ n, d9.bpc N n) ∞)
      (T : Qd CylModel (𝓡 3) e8 (N 0).aeb ∞),
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
      (∀ p : e8,
        -(3 / 4 : ℝ) * ε⁻¹ < ((N 0).dD (T p)).2 ↔ 0 < p.2) ∧
      range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) ∧
      (∀ p : e8, ((N 0).dD (T p)).1 = p.1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
        (N 0).dD (T p) = (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
    refine ⟨D, T 0, fun p hp => (ca0 p hp).trans (hF0 p), ?_, asP,
      fZR, r, hr, ?_⟩
    · intro p
      simpa only [heN 0] using kH 0 p
    · intro p hp
      simpa only [heN 0] using fZS p hp
  rw [hN0] at hout
  exact hUnion ▸ hout
theorem adtj :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qh (Qi ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ a : ℤ, C.shape = .forward a →
        ∃ (D : Qd CylModel (𝓡 3) e8 C.aeA ∞)
          (T : Qd CylModel (𝓡 3) e8 (C.b9 a).aeb ∞),
          (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
          (∀ p : e8,
            -(3 / 4 : ℝ) * ε⁻¹ < ((C.b9 a).dD (T p)).2 ↔ 0 < p.2) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) := by
  obtain ⟨ε₀, hε₀, cQ, yI⟩ := rW7.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep a hshape
  obtain ⟨D, T, alI, kH, hzero, _⟩ := yI C hε hsep a hshape
  exact ⟨D, T, alI, kH, hzero⟩
end PoincareMT.aaz
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
open Classical in
theorem aiV.aaJk
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀
    (_s : oG e S)
    (_hSR : S ⊆ interior R)
    (_hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (Q : OpenPartialHomeomorph X V3) (G : SimplicialComplex ℝ V3)
    (_hDQ : D ⊆ Q.source)
    (_hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (_hCQ : S ∩ frontier E ⊆ Q.source)
    (_hG : G.faces.Finite) (_hGs : G.space = Q '' (S ∩ frontier E))
    (_hpres : asa G.space)
    (_hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (_hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (_hcross : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : OpenPartialHomeomorph V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (_hmin : ∀ d : Set X × OpenPartialHomeomorph X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : OpenPartialHomeomorph V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (K : SimplicialComplex ℝ P2) (_hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (_hp : e5 e p K.space) (_hpi : InjOn p K.space)
    (_hps : p '' K.space=S∩E)
    (_hpp : ∀ z∈K.space,p z∈frontier E ↔ z∈B),
    let disks : Set (V2 → X) := {j |
      e5 e j D2 ∧ IsEmbedding (fun x : D2 => j x) ∧
      MapsTo j D2 E ∧ (∀ x : D2,j x∈frontier E ↔ (x : V2)∈Q2) ∧
      (¬ ∃ F : C(D2,frontier E),∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X)=j x) ∧
      (∀ y∈S∩frontier E,y∈j '' D2 →
        ∃ C : aes e (S∩E) (j '' D2) y true,
          (∀ v∈C.coordinates.source,C.chart.symm v∈E ↔ 0≤(C.coordinates v).1.2) ∧
          ∀ v∈C.coordinates.source,C.chart.symm v∈frontier E ↔ (C.coordinates v).1.2=0) ∧
      ∀ y∈S∩interior E,y∈j '' D2 →
        Nonempty (aes e (S∩E) (j '' D2) y false)}
    let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    ∃ f∈disks,
      (∀ k∈disks,Nat.card (ConnectedComponents (D2∩f ⁻¹' S : Set V2))≤
        Nat.card (ConnectedComponents (D2∩k ⁻¹' S : Set V2))) ∧
      Nonempty (aIt K.space D2 p f Q2) ∧
      ∃ (J : SimplicialComplex ℝ P2),J.faces.Finite ∧ J.space=a '' D2 ∧
        c8 P2 J.space (frontier J.space) ∧
        e5 e (f∘a.symm) J.space ∧ InjOn (f∘a.symm) J.space ∧
        MapsTo (f∘a.symm) J.space E ∧
        (∀ z∈J.space,(f∘a.symm) z∈frontier E ↔ z∈frontier J.space) ∧
        (∀ y∈S∩frontier E,y∈(f∘a.symm) '' J.space →
          ∃ C : aes e (S∩E) ((f∘a.symm) '' J.space) y true,
            (∀ v∈C.coordinates.source,C.chart.symm v∈E ↔ 0≤(C.coordinates v).1.2) ∧
            ∀ v∈C.coordinates.source,C.chart.symm v∈frontier E ↔ (C.coordinates v).1.2=0) ∧
        (∀ y∈S∩interior E,y∈(f∘a.symm) '' J.space →
          Nonempty (aes e (S∩E) ((f∘a.symm) '' J.space) y false)) ∧
        (¬ ∃ F : C(J.space,frontier E),∀ x : J.space,(x : P2)∈frontier J.space →
          (F x : X)=(f∘a.symm) x) ∧
        ∃ (C : aIt J.space K.space (f∘a.symm) p B)
          (M : aIt K.space J.space p (f∘a.symm) (frontier J.space)),
          (∀ i,c8 ℝ (M.pieces i) (M.pieces i∩frontier J.space)) ∧
          ¬∃ i,∃ A U : Set P2,
            c8 P2 A (U ∪ C.pieces i) ∧
            c8 ℝ U (U ∩ C.pieces i) ∧
            A ⊆ K.space ∧ A ∩ B = U := by
  classical
  intro X R E s hSR hn Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    K hK B p hp hpi hps hpp disks a
  have heE := b.dX2 he hdim hi
  have ad5 := b.bQQ he hdim hi
  have dX1 : ∀ x∈S∩frontier E,∃ H : OpenPartialHomeomorph X V3,
      x∈H.source ∧ H x=0 ∧
      (∀ i,(e i).symm.trans H∈jz V3) ∧
      (∀ y∈H.source,y∈S ↔ H y 1=0) ∧
      ∀ y∈H.source,y∈frontier E ↔ H y 0=0 := by
    intro x hx
    obtain ⟨C,hxC,_,_,hC0,hC,_,hCS,hCE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q hx)) univ isOpen_univ (mem_univ _)
    exact ftB Q hQ C hC (hCQ hx) hxC hC0 hCS hCE
  obtain ⟨f,hf,f7d,oq,J,hJ,hJs,C,aag,⟨M⟩⟩ :=
    b.aaH7 he hdim hi s K hK p hp hpi hps hpp dX1
  change J.space=a '' D2 at hJs
  have aaJl := hf
  obtain ⟨asx,hfi,hfE,aBq,cVm,hfbc,ftQ⟩ := hf
  have bze : Convex ℝ J.space := hJs.symm ▸
    (convex_closedBall (0 : V2) 1).linear_image a.toLinearMap
  have c0l : frontier J.space=a '' Q2 := by
    rw [hJs]
    change frontier (a.toHomeomorph '' D2)=a.toHomeomorph '' Q2
    rw [←a.toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (1:ℝ)≠0)]
  have bmC : c8 P2 J.space (frontier J.space) := by
    have hstd := (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
    have hh := hstd.affine_image a.toContinuousLinearMap.toContinuousAffineMap a.injective.injOn
    change c8 P2 (a '' D2) (a '' Q2) at hh
    rwa [←hJs,←c0l] at hh
  have wL (x : P2) (hx : x∈J.space) : a.symm x∈D2 := by
    obtain ⟨y,hy,rfl⟩ := hJs.subset hx
    simpa using hy
  have cW (x : P2) : x∈frontier J.space ↔ a.symm x∈Q2 := by
    rw [c0l]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨a.symm x,hx,a.apply_symm_apply x⟩
  let f0 : P2 → X := f∘a.symm
  have hf0 : e5 e f0 J.space :=
    asx.afH J hJ
      ((J.wY a.symm.toContinuousLinearMap.toContinuousAffineMap).afb hJ)
      wL
  have gSv : InjOn f0 J.space := by
    intro x hx y hy hxy
    exact a.symm.injective (congrArg Subtype.val (hfi.injective
      (a₁ := ⟨a.symm x,wL x hx⟩) (a₂ := ⟨a.symm y,wL y hy⟩) hxy))
  have mKp : MapsTo f0 J.space E := fun x hx => hfE (wL x hx)
  have ftS : ∀ z∈J.space,f0 z∈frontier E ↔ z∈frontier J.space :=
    fun z hz => (aBq ⟨a.symm z,wL z hz⟩).trans (cW z).symm
  have gSz : f0 '' J.space=f '' D2 := by
    rw [hJs,Set.image_image]
    simp only [f0,Function.comp_apply,a.symm_apply_apply]
  have qT8 : ∀ y∈S∩frontier E,y∈f0 '' J.space →
      ∃ C : aes e (S∩E) (f0 '' J.space) y true,
        (∀ v∈C.coordinates.source,C.chart.symm v∈E ↔ 0≤(C.coordinates v).1.2) ∧
        ∀ v∈C.coordinates.source,C.chart.symm v∈frontier E ↔ (C.coordinates v).1.2=0 := by
    intro y hy hyf
    rw [gSz]
    exact hfbc y hy (gSz.subset hyf)
  have qT9 : ∀ y∈S∩interior E,y∈f0 '' J.space →
      Nonempty (aes e (S∩E) (f0 '' J.space) y false) := by
    intro y hy hyf
    rw [gSz]
    exact ftQ y hy (gSz.subset hyf)
  have qUa : ¬ ∃ F : C(J.space,frontier E),∀ x : J.space,(x : P2)∈frontier J.space →
      (F x : X)=f0 x := by
    rintro ⟨F,hF⟩
    let H : D2 ≃ₜ J.space := (a.toHomeomorph.image D2).trans (Homeomorph.setCongr hJs.symm)
    refine cVm ⟨F.comp ⟨H,H.continuous⟩,?_⟩
    intro x
    have ke9 : a x∈frontier J.space :=
      (cW (a x)).mpr (by simpa only [a.symm_apply_apply] using x.property)
    have hh := hF ⟨a x,bmC.1 ke9⟩ ke9
    change (F ⟨a x,_⟩ : X)=f x
    simpa only [f0,Function.comp_apply,a.symm_apply_apply] using hh
  have awT := s.aaJm he
    (bDR ι κ L) hSR hn isClosed_closure ad5.2.1
    Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    heE K hK p hp hpi hps hpp J bze f0 hf0 gSv mKp ftS C M aag
  refine ⟨f,aaJl,f7d,oq,J,hJ,hJs,bmC,hf0,gSv,mKp,ftS,qT8,qT9,
    qUa,C,M,awT,?_⟩
  have aaJn : ¬∃ F : C(J.space,frontier E),∀ x : frontier J.space,
      (F ⟨x,bmC.1 x.property⟩ : X) = f0 x := by
    rintro ⟨F,hF⟩
    exact qUa ⟨F,fun x hx => hF ⟨x,hx⟩⟩
  have hb0 : ∀ x ∈ J.space,f0 x ∈ p '' K.space → f0 x ∈ frontier E →
      ∃ C : aes e (f0 '' J.space) (p '' K.space) (f0 x) true,
        (∀ z ∈ C.coordinates.source,C.chart.symm z ∈ E ↔ 0 ≤ (C.coordinates z).1.2) ∧
        ∀ z ∈ C.coordinates.source,C.chart.symm z ∈ frontier E ↔ (C.coordinates z).1.2 = 0 := by
    intro x hx hxp hxf
    obtain ⟨T,hTE,hTF⟩ := qT8 (f0 x) ⟨(hps.subset hxp).1,hxf⟩ (mem_image_of_mem f0 hx)
    rw [hps]
    exact T.ftG hTE hTF
  have hi0 : ∀ x ∈ J.space,f0 x ∈ p '' K.space → f0 x ∈ interior E →
      Nonempty (aes e (f0 '' J.space) (p '' K.space) (f0 x) false) := by
    intro x hx hxp hxf
    obtain ⟨T⟩ := qT9 (f0 x) ⟨(hps.subset hxp).1,hxf⟩ (mem_image_of_mem f0 hx)
    rw [hps]
    exact ⟨T.swap⟩
  apply s.aaGz ad5.1 heE J K hJ hK bmC
    hf0 hp gSv hpi mKp (fun x hx => (hps.subset (mem_image_of_mem p hx)).2)
    ftS hpp aaJn hb0 hi0 ?_ C M awT hps dX1
  intro k hk hki hkE hkp f66 hkb aOh
  apply aaId f ?_ J hJs k hk hki hkE hkp ?_ hkb aOh
  · intro k0 hk0 iO3 mKq hk0p iO4 hk0b aaJq
    have kS (j : V2 → X) (hj : MapsTo j D2 E) :
        D2 ∩ j ⁻¹' (p '' K.space) = D2 ∩ j ⁻¹' S := by
      ext x
      simp only [mem_inter_iff,mem_preimage,hps]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hj h.1⟩⟩
    have aaJr : ∀ y ∈ S ∩ frontier E,y ∈ k0 '' D2 →
        ∃ T : aes e (S ∩ E) (k0 '' D2) y true,
          (∀ z ∈ T.coordinates.source,T.chart.symm z ∈ E ↔ 0 ≤ (T.coordinates z).1.2) ∧
          ∀ z ∈ T.coordinates.source,T.chart.symm z ∈ frontier E ↔ (T.coordinates z).1.2 = 0 := by
      intro y hy hyk
      have hyE : y ∈ E := by
        obtain ⟨x,hx,rfl⟩ := hyk
        exact mKq hx
      have hh := hk0b y ⟨hps.symm.subset ⟨hy.1,hyE⟩,hy.2⟩ hyk
      rwa [hps] at hh
    have aaJs : ∀ y ∈ S ∩ interior E,y ∈ k0 '' D2 →
        Nonempty (aes e (S ∩ E) (k0 '' D2) y false) := by
      intro y hy hyk
      have hh := aaJq y ⟨hps.symm.subset ⟨hy.1,interior_subset hy.2⟩,hy.2⟩ hyk
      rwa [hps] at hh
    rw [kS f hfE,kS k0 mKq]
    exact f7d k0 ⟨hk0,iO3,mKq,hk0p,iO4,aaJr,aaJs⟩
  · rintro ⟨F,hF⟩
    exact f66 ⟨F,fun x => hF ⟨x,bmC.1 x.property⟩ x.property⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def ciS {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (x : (⋃ i, as0 (H i) : Set E)) : (⋃ i, B i : Set E) :=
  ⟨x,by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i,eCw (H i) hi⟩⟩
theorem aaWO {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) :
    Continuous (ciS H) := continuous_subtype_val.subtype_mk _
theorem aaUZ {E : Type*} [Qa E]
    {A B : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hA : Qf A) :
    Qf (as0 H) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hc (b : Bool) : Qf (range (fun x : A => (aEG H x b : E))) :=
    isCompact_range ((continuous_subtype_val.comp H.continuous).comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have he : as0 H = range (fun x : A => (aEG H x false : E)) ∪
      range (fun x : A => (aEG H x true : E)) := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      cases b
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨a,rfl⟩
    · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
      · exact ⟨(a,false),rfl⟩
      · exact ⟨(a,true),rfl⟩
  exact he ▸ (hc false).union (hc true)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem iQf
    {E : Type*} [Qa E] {M L : Set E} (G : Square ≃ₜ M) (b : Bool)
    (hL : ∀ y, (G y : E) ∈ L ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    {x : E} (hxM : x ∈ M) (hxL : x ∈ L) :
    ∃ t : I, (G (ag3 b t) : E) = x := by
  let y := G.symm ⟨x,hxM⟩
  have hy : (G y : E) = x := congrArg Subtype.val (G.apply_symm_apply ⟨x,hxM⟩)
  have fO := (hL y).mp (hy.symm ▸ hxL)
  let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
  have he : ag3 b t = y := Subtype.ext (Prod.ext fO.symm rfl)
  exact ⟨t,(congrArg (fun y => (G y : E)) he).trans hy⟩
theorem kgz
    {E X : Type*} [Qg E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (z : Bool → Σ s : K.acf 3, (D s).aP7) (A B : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hMB : ∀ i, (D (z i).1).carrier (z i).2 ⊆ B i) (flip : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G (z i).1 (z i).2
        ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G _ _ _).property⟩ : E × ℝ) =
        ((G (z i).1 (z i).2
          ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : ∀ i, x ∈ (D (z i).1).carrier (z i).2) (hxS : g x ∉ S) :
    (beA (H false) ⟨x,hMB false (hx false)⟩ : E) =
      beA (H true) ⟨x,hMB true (hx true)⟩ ∧
      (x ∈ akL (H false) ↔ x ∈ akL (H true)) := by
  rcases gTf K g hgi D (z false) (z true)
    (hx false) (hx true) hxS with heq | ⟨b,c,hb,hc,_⟩
  · have cps : (D (z false).1).carrier (z false).2 ⊆ B true := by
      exact (congrArg (fun w : Σ s : K.acf 3, (D s).aP7 =>
        (D w.1).carrier w.2) heq).subset.trans (hMB true)
    have aQ4 (y : Square) : (G (z false).1 (z false).2 y : E) = G (z true).1 (z true).2 y :=
      congrArg (fun w : Σ s : K.acf 3, (D s).aP7 => (G w.1 w.2 y : E)) heq
    have dYy (u t : I) :
        ((H true).symm ⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : E × ℝ) =
          ((G (z false).1 (z false).2
            ⟨(u,afQ (flip true) 0),u.property,(afQ (flip true) 0).property⟩ : E),(t : ℝ)) := by
      have hpoint : (⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : B true) =
        ⟨G (z true).1 (z true).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          hMB true (G _ _ _).property⟩ := Subtype.ext (aQ4 _)
      rw [hpoint,oA true,aQ4]
    let y := (G (z false).1 (z false).2).symm ⟨x,hx false⟩
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val ((G _ _).apply_symm_apply ⟨x,hx false⟩)
    have h₀ := kgs (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t
    have h₁ := kgs (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy u t
    refine ⟨by simpa only [hy] using h₀.trans h₁.symm,?_⟩
    have ht₀ := qY2 (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false)
    have ht₁ := qY2 (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy
    constructor
    · intro h
      exact (ht₁.symm.subset (ht₀.subset ⟨h,hx false⟩)).1
    · intro h
      exact (ht₀.symm.subset (ht₁.subset ⟨h,hx false⟩)).1
  · let side : Bool → Bool := Bool.rec b c
    have ao6 (i : Bool) : x ∈ (D (z i).1).side (z i).2 (side i) := by
      cases i
      · exact (D (z false).1).cMb _ _ hb
      · exact (D (z true).1).cMb _ _ hc
    choose t ht using fun i => iQf (G (z i).1 (z i).2)
      (side i) (hL _ _ _) (hx i) (ao6 i)
    have href := qYP K g hgi
      (fun i => (z i).1) (fun i => D (z i).1) (fun i => (z i).2) A B H
      (fun i => G (z i).1 (z i).2) hMB flip side
      (fun i => hW _ _) (fun i => hZ _ _) (fun i => hL _ _)
      oA (fun i => axC _ _) (t false) (t true) ((ht false).trans (ht true).symm)
      ((ht false).symm ▸ hxS)
    have aIF := aaVM K g hgi
      (fun i => (z i).1) (fun i => D (z i).1) (fun i => (z i).2) A B H
      (fun i => G (z i).1 (z i).2) hMB flip side
      (fun i => hW _ _) (fun i => hZ _ _) (fun i => hL _ _)
      oA (fun i => axC _ _) (t false) (t true) ((ht false).trans (ht true).symm)
      ((ht false).symm ▸ hxS)
    exact ⟨by simpa only [ht] using href.2,by simpa only [ht] using aIF⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def c41 {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) (t : I) : B :=
  H ⟨((H.symm x : E × ℝ).1,t),(H.symm x).property.1,t.property⟩
def cc4 {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) : Set E :=
  {(c41 H x 0 : E),(c41 H x 1 : E)}
def eg6 {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) : Set E :=
  {(c41 H x (bKb 0) : E),(c41 H x (bKb 1) : E)}
theorem mNl
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u s t : I) :
    (c41 H ⟨G ⟨(u,s),u.property,s.property⟩,hMB (G _).property⟩ t : E) =
      G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩ := by
  have h0 := dYv H G hMB flip oA u s
  have h1 := oA u t
  apply congrArg (fun x : B => (x : E)) (a₂ :=
    ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,hMB (G _).property⟩)
  apply H.symm.injective
  apply Subtype.ext
  simp only [c41,H.symm_apply_apply,h0,h1]
theorem kgC
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u t : I) :
    eg6 H ⟨G ⟨(u,t),u.property,t.property⟩,hMB (G _).property⟩ =
      {(G ⟨(u,bKb 0),u.property,(bKb 0).property⟩ : E),
        (G ⟨(u,bKb 1),u.property,(bKb 1).property⟩ : E)} := by
  rw [eg6,mNl H G hMB flip oA,
    mNl H G hMB flip oA]
  cases flip
  · rfl
  · have h0 : afQ true (bKb 0) = bKb 1 := by
      apply Subtype.ext
      change 1-(1/4+(0 : ℝ)/2) = 1/4+1/2
      norm_num
    have h1 : afQ true (bKb 1) = bKb 0 := by
      apply Subtype.ext
      change 1-(1/4+(1 : ℝ)/2) = 1/4+0/2
      norm_num
    rw [h0,h1]
    exact pair_comm _ _
theorem qY4
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hC : ∀ x, (C x : E) = H (a56 A x)) (x : akL H) (t : I) :
    (c41 C x t : E) =
      c41 H ⟨x,bul H x.property⟩ (bKb t) := by
  let y := C.symm x
  have hx : (x : E) = H (a56 A y) := by
    simpa only [y,C.apply_symm_apply] using hC y
  have hsource : H.symm ⟨x,bul H x.property⟩ = a56 A y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  change (C ⟨((y : E × ℝ).1,t),y.property.1,t.property⟩ : E) = _
  rw [hC]
  unfold c41
  apply congrArg (fun z => (H z : E))
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun z : (A ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) hsource).symm
  · rfl
theorem qY3
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hC : ∀ x, (C x : E) = H (a56 A x)) (x : akL H) :
    cc4 C x = eg6 H ⟨x,bul H x.property⟩ := by
  simp only [cc4,eg6,qY4 H C hC]
theorem aaWQ
    {E : Type*} [Qg E] [NormedSpace ℝ E]
    {A B M : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip b : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ t, (G (ag3 b t) : E) =
      AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ))
    (t : I) :
    eg6 H ⟨G (ag3 b t),hMB (G _).property⟩ =
      {AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (1/4 : ℝ),
        AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (3/4 : ℝ)} := by
  have he : eg6 H ⟨G (ag3 b t),hMB (G _).property⟩ =
      {(G (ag3 b (bKb 0)) : E),(G (ag3 b (bKb 1)) : E)} := by
    cases b
    · exact kgC H G hMB flip oA 0 t
    · exact kgC H G hMB flip oA 1 t
  rw [he,kH (bKb 0),kH (bKb 1)]
  norm_num [bKb]
theorem aaWP
    {E : Type*} [Qg E] [NormedSpace ℝ E]
    {a b c d : E} (h : ({a,b} : Set E) = {c,d}) :
    ({AffineMap.lineMap a b (1/4 : ℝ),AffineMap.lineMap a b (3/4 : ℝ)} : Set E) =
      {AffineMap.lineMap c d (1/4 : ℝ),AffineMap.lineMap c d (3/4 : ℝ)} := by
  rcases pair_eq_pair_iff.mp h with ⟨hac,hbd⟩ | ⟨had,hbc⟩
  · rw [hac,hbd]
  · rw [had,hbc]
    have h0 : AffineMap.lineMap d c (1/4 : ℝ) = AffineMap.lineMap c d (3/4 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    have h1 : AffineMap.lineMap d c (3/4 : ℝ) = AffineMap.lineMap c d (1/4 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [h0,h1,pair_comm]
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def mNh (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) (t : I) : I :=
  ⟨δ+(1-2*δ)*(t : ℝ),by
    have hc : 0 < 1-2*δ := by linarith
    constructor
    · nlinarith [mul_nonneg (le_of_lt hc) t.property.1]
    · nlinarith [mul_nonneg (le_of_lt hc) (sub_nonneg.mpr t.property.2)]⟩
theorem aaVO (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) (t : I) :
    (mNh δ hδ kF t : ℝ) ∈ Icc δ (1-δ) := by
  have hc : 0 ≤ 1-2*δ := by linarith
  change δ+(1-2*δ)*(t : ℝ) ∈ _
  constructor
  · nlinarith [mul_nonneg hc t.property.1]
  · nlinarith [mul_nonneg hc (sub_nonneg.mpr t.property.2)]
def dtR {E : Type*} (A : Set E) (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2)
    (x : (A ×ˢ I : Set (E × ℝ))) : (A ×ˢ I : Set (E × ℝ)) :=
  ⟨((x : E × ℝ).1,mNh δ hδ kF ⟨(x : E × ℝ).2,x.property.2⟩),
    x.property.1,(mNh δ hδ kF _).property⟩
def aJS {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (δ : ℝ) : Set F :=
  {y | ∃ hy : y ∈ B, (H.symm ⟨y,hy⟩ : E × ℝ).2 ∈ Icc δ (1-δ)}
theorem cEt {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (δ : ℝ) :
    aJS H δ ⊆ B := fun _ hx => hx.choose
theorem aaVP {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) :
    aJS H δ = range (fun x => (H (dtR A δ hδ kF x) : F)) := by
  have hc : 0 < 1-2*δ := by linarith
  ext y
  constructor
  · rintro ⟨hy,ju⟩
    let z := H.symm ⟨y,hy⟩
    let t : I := ⟨((z : E × ℝ).2-δ)/(1-2*δ),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr ju.1) (le_of_lt hc)
      · apply (div_le_one hc).mpr
        dsimp [z]
        linarith [ju.2]⟩
    let x : (A ×ˢ I : Set (E × ℝ)) := ⟨((z : E × ℝ).1,t),z.property.1,t.property⟩
    have hx : dtR A δ hδ kF x = z := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change δ+(1-2*δ)*(((z : E × ℝ).2-δ)/(1-2*δ)) = (z : E × ℝ).2
        rw [mul_div_cancel₀ _ hc.ne']
        ring
    refine ⟨x,?_⟩
    change (H (dtR A δ hδ kF x) : F) = y
    rw [hx]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨y,hy⟩)
  · rintro ⟨x,rfl⟩
    refine ⟨(H _).property,?_⟩
    change (H.symm (H _) : E × ℝ).2 ∈ _
    rw [H.symm_apply_apply]
    exact aaVO δ hδ kF ⟨(x : E × ℝ).2,x.property.2⟩
theorem qYQ
    {E F : Type*} [Qg E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qg F] [NormedSpace ℝ F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8)
    (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) :
    ∃ C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ aJS H δ, C.f8 ∧
      ∀ x, (C x : F) = H (dtR A δ hδ kF x) := by
  obtain ⟨f,hf,aeh⟩ := hH
  obtain ⟨K,hK,hKs,hKf⟩ := hf
  let q : (E × ℝ) →ᴬ[ℝ] (E × ℝ) :=
    ((ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap).prod
      (ContinuousAffineMap.const ℝ (E × ℝ) δ +
        (1-2*δ) • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hq (x : (A ×ˢ I : Set (E × ℝ))) : q x = (dtR A δ hδ kF x : E × ℝ) := rfl
  have aMB : MapsTo q (A ×ˢ I) (A ×ˢ I) := by
    intro x hx
    rw [hq ⟨x,hx⟩]
    exact (dtR A δ hδ kF ⟨x,hx⟩).property
  have akv : fF q (A ×ˢ I) :=
    ⟨K,hK,hKs,K.wY q⟩
  have hcomp : fF (f ∘ q) (A ×ˢ I) :=
    (show fF f (A ×ˢ I) from ⟨K,hK,hKs,hKf⟩).comp akv aMB
  have hval (x : (A ×ˢ I : Set (E × ℝ))) :
      (f ∘ q) x = (H (dtR A δ hδ kF x) : F) := by
    rw [Function.comp_apply,hq,←aeh]
  have hinj : InjOn (f ∘ q) (A ×ˢ I) := by
    intro x hx y hy he
    have ht := H.injective (Subtype.ext ((hval ⟨x,hx⟩).symm.trans (he.trans (hval ⟨y,hy⟩))))
    have hp := congrArg (fun x : (A ×ˢ I : Set (E × ℝ)) => (x : E × ℝ)) ht
    apply Prod.ext
    · have hh := congrArg Prod.fst hp
      exact hh
    · have hh := congrArg Prod.snd hp
      change δ+(1-2*δ)*x.2 = δ+(1-2*δ)*y.2 at hh
      have hc : 0 < 1-2*δ := by linarith
      nlinarith
  have himage : (f ∘ q) '' (A ×ˢ I) = aJS H δ := by
    rw [aaVP H δ hδ kF]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(hval _).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,hval x⟩
  have hex := hcomp.akI hinj
  rw [himage] at hex
  obtain ⟨C,hC,hCv⟩ := hex
  exact ⟨C,hC,fun x => (hCv x).trans (hval x)⟩
theorem aaVQ {E : Type*} [Qa E] (A : Set E)
    (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) (x : (A ×ˢ I : Set (E × ℝ))) :
    dtR A δ hδ kF (dtS A x) =
      dtS A (dtR A δ hδ kF x) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change δ+(1-2*δ)*(1-(x : E × ℝ).2) = 1-(δ+(1-2*δ)*(x : E × ℝ).2)
    ring
theorem qYR
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ aJS H δ)
    (hC : ∀ x, (C x : E) = H (dtR A δ hδ kF x)) (x : aJS H δ) :
    (beA C x : E) =
      beA H ⟨x,cEt H δ x.property⟩ := by
  let y := C.symm x
  have hx : (x : E) = H (dtR A δ hδ kF y) := by
    simpa only [y,C.apply_symm_apply] using hC y
  have hsource : H.symm ⟨x,cEt H δ x.property⟩ = dtR A δ hδ kF y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  change (C (dtS A y) : E) =
    H (dtS A (H.symm ⟨x,cEt H δ x.property⟩))
  rw [hC,aaVQ,hsource]
theorem aaVR
    {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B B₀ B₁ : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (h₀ : ∀ x, (H x : F) ∈ B₀ ↔ (x : E × ℝ).2 = 0)
    (h₁ : ∀ x, (H x : F) ∈ B₁ ↔ (x : E × ℝ).2 = 1)
    (δ : ℝ) (hδ : 0 < δ) : Disjoint (aJS H δ) (B₀ ∪ B₁) := by
  apply disjoint_left.mpr
  rintro x ⟨hx,ju⟩ (hcap | hcap)
  · have hh := (h₀ (H.symm ⟨x,hx⟩)).mp
      (by simpa only [H.apply_symm_apply] using hcap)
    linarith [ju.1]
  · have hh := (h₁ (H.symm ⟨x,hx⟩)).mp
      (by simpa only [H.apply_symm_apply] using hcap)
    linarith [ju.2]
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace IsCoveringMap
private theorem rtl
    {X : Type*} [Qa X] [T2Space X]
    {n : ℕ} (arc : Fin n → C(unitInterval, X))
    (hdis : Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))))
    (f : C(unitInterval, X)) (hf : range f ⊆ ⋃ i, range (arc i))
    (i : Fin n) (s : unitInterval) (hs : f s ∈ range (arc i)) :
    range f ⊆ range (arc i) := by
  let f' : C(unitInterval, (⋃ i, range (arc i))) :=
    ⟨fun t => ⟨f t, hf ⟨t, rfl⟩⟩, f.continuous.subtype_mk _⟩
  have hclopen := Poincare.Topology.i09
    (fun i => range (arc i)) (fun i => (isCompact_range (arc i).continuous).isClosed) hdis i
  rintro _ ⟨t, rfl⟩
  exact hclopen.map_mem f'.continuous s hs t
theorem ab8P
    {X Y : Type*} [Qa X] [Qa Y]
    [T2Space X] [CompactSpace X] [T2Space Y]
    {c : C(X, unitInterval × Y)} (hc : Qj c) (theta : Y)
    {n : ℕ} (arc : Fin n → C(unitInterval, X))
    (hi : ∀ i, IsEmbedding (arc i))
    (hdis : Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))))
    (oL : (⋃ i, range (arc i)) = {x | (c x).2 = theta}) :
    ∀ i, ∃ H : unitInterval ≃ₜ unitInterval, ∀ t, H t = (c (arc i t)).1 := by
  obtain ⟨m, lift, _, kql, nbr, nbs, _⟩ := hc.ab8Q theta
  intro i
  have hstart : arc i 0 ∈ ⋃ k, range (lift k) := by
    rw [nbr, ← oL]
    exact mem_iUnion.mpr ⟨i, 0, rfl⟩
  obtain ⟨k, s, hs⟩ := mem_iUnion.mp hstart
  have hto : range (arc i) ⊆ range (lift k) :=
    rtl lift kql (arc i)
      (by rw [nbr, ← oL]; exact subset_iUnion (fun j => range (arc j)) i) k 0 ⟨s, hs⟩
  have c3y : range (lift k) ⊆ range (arc i) :=
    rtl arc hdis (lift k)
      (by rw [oL, ← nbr]; exact subset_iUnion (fun j => range (lift j)) k) i s ⟨0, hs.symm⟩
  let f : C(unitInterval, unitInterval) := ⟨fun t => (c (arc i t)).1, by fun_prop⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro t u htu
      obtain ⟨r, hr⟩ := hto ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hto ⟨u, rfl⟩
      have hrs : r = s := by
        change (c (arc i t)).1 = (c (arc i u)).1 at htu
        rw [← hr, ← hs, nbs, nbs] at htu
        exact htu
      exact (hi i).injective (hr.symm.trans (hrs ▸ hs))
    · intro t
      obtain ⟨s, hs⟩ := c3y ⟨t, rfl⟩
      refine ⟨s, ?_⟩
      change (c (arc i s)).1 = t
      rw [hs, nbs]
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed
    f.continuous f.continuous.isClosedMap, fun _ => rfl⟩
end IsCoveringMap
namespace PoincareMT.aY
open wZ
theorem i0J (H : unitInterval ≃ₜ unitInterval)
    (side : Bool) : H.symm (if side then 1 else 0) = 0 ∨ H.symm (if side then 1 else 0) = 1 := by
  have hmono := H.continuous.strictMono_of_inj H.injective
  rcases hmono with hmono | hanti
  · have h0 : H 0 = 0 := by
      apply le_antisymm
      · simpa using hmono.monotone (show (0 : unitInterval) ≤ H.symm 0 from bot_le)
      · exact bot_le
    have h1 : H 1 = 1 := by
      apply le_antisymm
      · exact le_top
      · simpa using hmono.monotone (show H.symm 1 ≤ (1 : unitInterval) from le_top)
    cases side
    · exact Or.inl (H.injective (by simpa using h0.symm))
    · exact Or.inr (H.injective (by simpa using h1.symm))
  · have h0 : H 0 = 1 := by
      apply le_antisymm
      · exact le_top
      · simpa using hanti.antitone (show (0 : unitInterval) ≤ H.symm 1 from bot_le)
    have h1 : H 1 = 0 := by
      apply le_antisymm
      · simpa using hanti.antitone (show H.symm 0 ≤ (1 : unitInterval) from le_top)
      · exact bot_le
    cases side
    · exact Or.inr (H.injective (by simpa using h1.symm))
    · exact Or.inl (H.injective (by simpa using h0.symm))
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Ann" => m9 8 1
theorem ab8R
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    (j : ℝ × ℝ → X0) (arc : C(unitInterval, Ann))
    (hi : IsEmbedding arc) (param : ℝ → ℝ × ℝ)
    (u7 : ∀ t : unitInterval, param t = (arc t : ℝ × ℝ))
    (hPL : fF param (Icc (0 : ℝ) 1))
    (hsource : e5 e (j ∘ param) (Icc (0 : ℝ) 1))
    (hmark : ∀ t, j (arc t) ∈ frontier R ↔ t = 0 ∨ t = 1)
    (s r : unitInterval) (hr : r = 0 ∨ r = 1) :
    ∃ (tail : C(unitInterval, Ann)) (q : ℝ → ℝ × ℝ),
      fF q (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, q t = (tail t : ℝ × ℝ)) ∧
      e5 e (j ∘ q) (Icc (0 : ℝ) 1) ∧
      tail 0 = arc s ∧ tail 1 = arc r ∧
      range tail ⊆ range arc ∧ j (tail 1) ∈ frontier R ∧
      (s = r → ∀ t, tail t = arc s) ∧
      (s ≠ r → IsEmbedding tail) ∧
      (s ≠ r → ∀ t, j (tail t) ∈ frontier R → t = 0 ∨ t = 1) := by
  let f : ℝ →ᴬ[ℝ] ℝ := ((r : ℝ) - (s : ℝ)) • ContinuousAffineMap.id ℝ ℝ +
    ContinuousAffineMap.const ℝ ℝ (s : ℝ)
  have hf (t : ℝ) : f t = ((r : ℝ) - (s : ℝ)) * t + (s : ℝ) := rfl
  have bFy : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [hf]
    have h := (convex_Icc (0 : ℝ) 1) s.property r.property
      (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul] at h
    change 0 ≤ _ ∧ _ ≤ 1 at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  let fI : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨f t, bFy t.property⟩, by fun_prop⟩
  let tail := arc.comp fI
  let q := param ∘ f
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have asx : fF f (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKI, K.wY f⟩
  have akv : fF q (Icc (0 : ℝ) 1) := hPL.comp asx bFy
  have aWh : e5 e (j ∘ q) (Icc (0 : ℝ) 1) := by
    have h := hsource.afH K hK (hKI.symm ▸ asx)
      (show MapsTo f K.space (Icc (0 : ℝ) 1) from hKI.symm ▸ bFy)
    simpa only [hKI, q, Function.comp_def] using h
  have hf0 : fI 0 = s := by apply Subtype.ext; change f 0 = _; rw [hf]; ring
  have hf1 : fI 1 = r := by apply Subtype.ext; change f 1 = _; rw [hf]; ring
  refine ⟨tail, q, akv, fun t => u7 (fI t), aWh,
    congrArg arc hf0, congrArg arc hf1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨fI t, rfl⟩
  · change j (arc (fI 1)) ∈ frontier R
    rw [hf1]
    exact (hmark r).mpr hr
  · intro hsr t
    apply congrArg arc
    apply Subtype.ext
    change f t = (s : ℝ)
    rw [hf, hsr]
    ring
  · intro hsr
    apply hi.comp
    apply fI.continuous.isClosedEmbedding ?_ |>.isEmbedding
    intro t u htu
    have hh := congrArg Subtype.val htu
    change f t = f u at hh
    rw [hf, hf] at hh
    have hne : (r : ℝ) - (s : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hsr (Subtype.ext h.symm))
    exact Subtype.ext (mul_left_cancel₀ hne (by linarith))
  · intro hsr t ht
    have hh := (hmark (fI t)).mp ht
    have hsr' : (s : ℝ) ≠ (r : ℝ) := fun h => hsr (Subtype.ext h)
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hs0 := s.property.1
    have hs1 := s.property.2
    rcases hr with hr | hr <;> rcases hh with hh | hh
    all_goals
      have hh' := congrArg Subtype.val hh
      change f t = _ at hh'
      rw [hf, hr] at hh'
      norm_num at hh'
    · right
      apply Subtype.ext
      change (t : ℝ) = 1
      have hs : (s : ℝ) ≠ 0 := by simpa [hr] using hsr'
      have hz : (s : ℝ) * (1 - (t : ℝ)) = 0 := by nlinarith
      have ht := (mul_eq_zero.mp hz).resolve_left hs
      linarith
    · left
      apply Subtype.ext
      change (t : ℝ) = 0
      nlinarith
    · left
      apply Subtype.ext
      change (t : ℝ) = 0
      nlinarith
    · right
      apply Subtype.ext
      change (t : ℝ) = 1
      have hs : (s : ℝ) ≠ 1 := by simpa [hr] using hsr'
      have hz : (1 - (s : ℝ)) * (1 - (t : ℝ)) = 0 := by nlinarith
      have ht := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs.symm)
      linarith
theorem dKk.rrC
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {j : ℝ × ℝ → X0} {oF : C(H0, H0)} {c : C(Ann, unitInterval × C0)}
    (awT : dKk e R j oF c)
    (hc : Qj c) (xi : C0) :
    ∃ (n : ℕ) (arc : Fin n → C(unitInterval, Ann))
      (param : Fin n → ℝ → ℝ × ℝ) (H : Fin n → unitInterval ≃ₜ unitInterval),
      (∀ i, IsEmbedding (arc i)) ∧
      (∀ i, fF (param i) (Icc (0 : ℝ) 1)) ∧
      (∀ i (t : unitInterval), param i t = (arc i t : ℝ × ℝ)) ∧
      (∀ i, e5 e (j ∘ param i) (Icc (0 : ℝ) 1)) ∧
      Pairwise (fun i k => Disjoint (range (arc i)) (range (arc k))) ∧
      (⋃ i, range (arc i)) = {z | (c z).2 = xi} ∧
      (∀ i t, j (arc i t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
      (∀ i t, H i t = (c (arc i t)).1) ∧
      (∀ i (s : unitInterval) (side : Bool),
        ∃ (tail : C(unitInterval, Ann)) (q : ℝ → ℝ × ℝ),
          fF q (Icc (0 : ℝ) 1) ∧
          (∀ t : unitInterval, q t = (tail t : ℝ × ℝ)) ∧
          e5 e (j ∘ q) (Icc (0 : ℝ) 1) ∧
          tail 0 = arc i s ∧ c (tail 1) = (if side then 1 else 0, xi) ∧
          range tail ⊆ range (arc i) ∧ j (tail 1) ∈ frontier R ∧
          (∀ t, (c (tail t)).2 = xi) ∧
          ((c (arc i s)).1 = (if side then 1 else 0) → ∀ t, tail t = arc i s) ∧
          ((c (arc i s)).1 ≠ (if side then 1 else 0) → IsEmbedding tail) ∧
          ((c (arc i s)).1 ≠ (if side then 1 else 0) →
            ∀ t, j (tail t) ∈ frontier R → t = 0 ∨ t = 1)) ∧
      ∀ i k s t, c (arc i s) = c (arc k t) → arc i s ≠ arc k t → i ≠ k := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : CompactSpace Ann := dO.axd.compactSpace
  obtain ⟨n, arc, param, hi, hPL, u7, hsource, hdis, oL, _, hmark⟩ := awT xi
  have ab8S := hc.ab8P xi arc hi hdis oL
  choose H hH using ab8S
  have zW (i : Fin n) (t : unitInterval) : (c (arc i t)).2 = xi :=
    oL.subset (mem_iUnion.mpr ⟨i, t, rfl⟩)
  refine ⟨n, arc, param, H, hi, hPL, u7, hsource, hdis, oL, hmark, hH, ?_, ?_⟩
  · intro i s side
    let r := (H i).symm (if side then 1 else 0)
    have hr : r = 0 ∨ r = 1 := i0J (H i) side
    obtain ⟨tail, q, hq, hqt, aWh, hzero, hone, hsub, j6, hconstant, aQ8, kZ⟩ :=
      ab8R j (arc i) (hi i) (param i) (u7 i)
        (hPL i) (hsource i) (hmark i) s r hr
    have nbt : (c (arc i r)).1 = (if side then 1 else 0) := by
      rw [← hH]
      exact (H i).apply_symm_apply _
    have hne (h : (c (arc i s)).1 ≠ (if side then 1 else 0)) : s ≠ r := by
      intro hsr
      exact h (hsr ▸ nbt)
    refine ⟨tail, q, hq, hqt, aWh, hzero, ?_, hsub, j6, ?_, ?_,
      fun h => aQ8 (hne h), fun h => kZ (hne h)⟩
    · rw [hone]
      exact Prod.ext nbt (zW i r)
    · intro t
      obtain ⟨u, hu⟩ := hsub ⟨t, rfl⟩
      rw [← hu]
      exact zW i u
    · intro hs
      apply hconstant
      apply (H i).injective
      rw [hH, hH, hs, nbt]
  · intro i k s t aap hne hik
    subst k
    have hst : s = t := (H i).injective (by
      rw [hH, hH]
      exact congrArg Prod.fst aap)
    exact hne (congrArg (arc i) hst)
structure gdo
    {ι : Type*} (e : ι → Qb X0 V3) (R : Set X0)
    (j : ℝ × ℝ → X0) (c : C(Ann, unitInterval × C0)) (x : Ann) (side : Bool)
    (tail : C(unitInterval, Ann)) (q : ℝ → ℝ × ℝ) : Prop where
  bno : fF q (Icc (0 : ℝ) 1)
  parameter : ∀ t : unitInterval, q t = (tail t : ℝ × ℝ)
  rrJ : e5 e (j ∘ q) (Icc (0 : ℝ) 1)
  start : tail 0 = x
  endpoint : c (tail 1) = (if side then 1 else 0, (c x).2)
  embedding : IsEmbedding tail
  phase : ∀ t, (c (tail t)).2 = (c x).2
  proper : ∀ t, j (tail t) ∈ frontier R ↔ t = 1
theorem dKk.rrH
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {j : ℝ × ℝ → X0} {oF : C(H0, H0)} {c : C(Ann, unitInterval × C0)}
    (awT : dKk e R j oF c)
    (hc : Qj c) (x : Bool → Ann)
    (hnot : ∀ s, j (x s) ∉ frontier R) (aap : c (x false) = c (x true))
    (side : Bool → Bool) :
    ∃ (tail : Bool → C(unitInterval, Ann)) (q : Bool → ℝ → ℝ × ℝ),
      (∀ s, gdo e R j c (x s) (side s) (tail s) (q s)) ∧
      (x false ≠ x true → Disjoint (range (tail false)) (range (tail true))) := by
  classical
  let xi := (c (x false)).2
  obtain ⟨n, arc, _, _, _, _, _, _, hdis, oL, _, _, htail, ig6⟩ :=
    awT.rrC hc xi
  have hxi (s : Bool) : (c (x s)).2 = xi := by
    cases s
    · rfl
    · exact congrArg Prod.snd aap.symm
  have aAW (s : Bool) : ∃ i t, arc i t = x s := by
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp (oL.symm.subset (hxi s))
    exact ⟨i, t, ht⟩
  choose idx start hstart using aAW
  have hex (s : Bool) : ∃ (tail : C(unitInterval, Ann)) (q : ℝ → ℝ × ℝ),
      gdo e R j c (x s) (side s) tail q ∧
      range tail ⊆ range (arc (idx s)) := by
    obtain ⟨tail, q, hq, hqt, aWh, hzero, ab8T, hsub, j6,
        zW, hconstant, aQ8, kZ⟩ := htail (idx s) (start s) (side s)
    rw [hstart] at hzero hconstant aQ8 kZ
    have hne : (c (x s)).1 ≠ (if side s then 1 else 0) := by
      intro heq
      have h := hconstant heq 1
      rw [h] at j6
      exact hnot s j6
    refine ⟨tail, q, ⟨hq, hqt, aWh, hzero, ?_, aQ8 hne, ?_, ?_⟩, hsub⟩
    · rw [hxi]
      exact ab8T
    · intro t
      exact (zW t).trans (hxi s).symm
    · intro t
      constructor
      · intro ht
        rcases kZ hne t ht with ht0 | ht1
        · rw [ht0, hzero] at ht
          exact (hnot s ht).elim
        · exact ht1
      · rintro rfl
        exact j6
  choose tail q z4 hsub using hex
  refine ⟨tail, q, z4, ?_⟩
  intro hne
  have hi : idx false ≠ idx true := ig6 (idx false) (idx true)
    (start false) (start true) (by rw [hstart, hstart]; exact aap)
    (by rw [hstart, hstart]; exact hne)
  exact (hdis hi).mono (hsub false) (hsub true)
theorem dKk.rrI
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {j : ℝ × ℝ → X0} {oF : C(H0, H0)} {c : C(Ann, unitInterval × C0)}
    (awT : dKk e R j oF c)
    (hc : Qj c) (x : Ann) (hnot : j x ∉ frontier R) (side : Bool) :
    ∃ (tail : C(unitInterval, Ann)) (q : ℝ → ℝ × ℝ),
      gdo e R j c x side tail q := by
  obtain ⟨tail, q, z4, _⟩ := awT.rrH hc (fun _ => x)
    (fun _ => hnot) rfl (fun _ => side)
  exact ⟨tail false, q false, z4 false⟩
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
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab7j
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi psi : C(H0, H0))
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
    {R A : Set X0} (heR : j3 e R) (hA : Qf A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0))
    (geometry : b3M e R psi a b)
    (hcover : ∀ theta ∈ ({a, b} : Set ℝ),
      Qj (bnJ phi (frontier R) theta))
    (yP : ∀ theta ∈ ({a, b} : Set ℝ), ∀ T : Set X0, T.Nonempty →
      T ⊆ R ∩ wM psi ⁻¹' {(theta : C0)} →
      (∀ x ∈ T, connectedComponentIn
        (R ∩ wM psi ⁻¹' {(theta : C0)}) x = T) →
      (T ∩ frontier R).Nonempty)
    {cut alpha beta : ℝ} (aal : cut < alpha) (e5c : alpha < beta)
    (aam : beta < cut + p)
    (hR : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG psi ⁻¹' {(alpha : C0), (beta : C0)}) :
    ∃ (oF : C(H0, H0)) (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → ℝ × ℝ → X0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
      Nonempty (psi.HomotopyRel oF B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
      wM oF = wM psi ∧
      R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta ∧
      (∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Ann) =
        R ∩ wM oF ⁻¹' {((if s then b else a : ℝ) : C0)}) ∧
      Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)) ∧
      (∀ i, e5 e (j i) Ann ∧
        Topology.IsEmbedding (fun z : Ann => j i z) ∧
        (∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
          j i z ∈ frontier R) ∧
        (∃ aeY ∈ ({alpha, beta} : Set ℝ), ∃ awi ∈ ({alpha, beta} : Set ℝ),
          ∃ c : C(Ann, unitInterval × C0), Qj c ∧
            (∀ z : Ann, q5 oF (j i z) =
              bw4 aeY awi
                ((if i.1 then b else a : ℝ) : C0) (c z)) ∧
            dKk e R (j i) oF c)) ∧
      ∃ G : (q5 psi).HomotopyRel
          (q5 oF) (interior R)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1.2 = (Q0 (q5 psi x)).1.2) ∧
        ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta := by
  classical
  let theta (s : Bool) : ℝ := if s then b else a
  have lX (s : Bool) : theta s ∈ ({a, b} : Set ℝ) := by cases s <;> simp [theta]
  have bnf : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  have hne (s : Bool) : (theta s : C0) ≠ (theta (!s) : C0) := by
    cases s
    · exact bnf
    · exact bnf.symm
  have acg := ab7k e phi psi heR hA hAR
    nT ha hab hb hreg geometry hcover yP
  choose n T hT hdis aDX using (fun s : Bool => acg (theta s) (lX s))
  let I := Σ s : Bool, Fin (n s)
  let S (i : I) := T i.1 i.2
  have hS (i : I) : S i ⊆ R ∩ wM psi ⁻¹' {(theta i.1 : C0)} := by
    rw [← hT i.1]
    exact subset_iUnion (T i.1) i.2
  choose H j hj hJ hmark using (fun i : I => (aDX i.1 i.2).2.2.2)
  have himage (i : I) : j i '' Ann = S i := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hJ i ⟨z, hz⟩]
      exact (H i ⟨z, hz⟩).property
    · intro hx
      refine ⟨H i |>.symm ⟨x, hx⟩, (H i |>.symm ⟨x, hx⟩).property, ?_⟩
      rw [hJ]
      exact congrArg Subtype.val ((H i).apply_symm_apply ⟨x, hx⟩)
  have hji (i : I) : Topology.IsEmbedding (fun z : Ann => j i z) := by
    have hh : (fun z : Ann => j i z) = fun z => (H i z : X0) := funext (hJ i)
    rw [hh]
    exact Topology.IsEmbedding.subtypeVal.comp (H i).isEmbedding
  have hjR (i : I) : MapsTo (j i) Ann R := by
    intro z hz
    exact (hS i (himage i ▸ (show j i z ∈ j i '' Ann from ⟨z, hz, rfl⟩))).1
  have lW (i : I) (z : Ann) :
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔ j i z ∈ frontier R := by
    rw [hJ]
    exact hmark i z
  have hdisjoint : Pairwise (fun i k : I => Disjoint (j i '' Ann) (j k '' Ann)) := by
    intro i k hik
    rw [himage, himage]
    rcases i with ⟨s, i⟩
    rcases k with ⟨t, k⟩
    by_cases hst : s = t
    · subst t
      exact hdis s (fun h => hik (by cases h; rfl))
    · apply disjoint_left.mpr
      intro x hxi hxk
      have hi := (hS ⟨s, i⟩ hxi).2
      have hk := (hS ⟨t, k⟩ hxk).2
      have heq : (theta s : C0) = (theta t : C0) := hi.symm.trans hk
      cases s <;> cases t
      · exact hst rfl
      · exact bnf heq
      · exact bnf heq.symm
      · exact hst rfl
  have hex (i : I) := ab7a hd phi psi aad heR hA hAR
    nT (hne i.1) (hreg _ (lX i.1)) (geometry.aHW false).1
    (show frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {(theta i.1 : C0)}) ∪
          (R ∩ wM psi ⁻¹' {(theta (!i.1) : C0)})) from by
      cases hi : i.1
      · simpa only [hi, theta, Bool.not_false, Bool.false_eq_true, if_false, if_true] using
          (geometry.aHW false).2.1
      · simpa only [hi, theta, Bool.not_true, Bool.false_eq_true, if_false, if_true, union_comm] using
          (geometry.aHW false).2.1)
    (hcover _ (lX i.1)) (hS i) (aDX i.1 i.2).2.2.1
    (H i) (j i) (hj i) (hJ i) (hmark i) aal e5c aam hR bex
  choose q v w hq hqv hw hw1 e46 a94 hhom kJ halt using hex
  have zW (i : I) (z : Ann) : (Q0 (v i z)).1.2 =
      (Q0 (q5 psi (j i z))).1.2 := by
    rw [kJ]
    symm
    rw [← bnI]
    exact (hS i (himage i ▸ (show j i z ∈ j i '' Ann from ⟨z, z.property, rfl⟩))).2
  have e3C (i : I) (z : Ann) : (Q0 (v i z)).2 ∈ AddCircle.nV p alpha beta := by
    obtain ⟨aeY, aPB, awi, bov, c, _, hvalue, _⟩ := halt i
    rw [hvalue]
    change (Q0 (bw4 aeY awi _ (c z))).2 ∈ _
    rw [c52]
    refine ⟨(awi - aeY) * ((c z).1 : ℝ) + aeY, ?_, rfl⟩
    have ht := (c z).1.property
    rcases aPB with rfl | rfl <;> rcases bov with rfl | rfl <;>
      constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨oF, alb, gYm, dKi, rs7, hvalue, e45, G, ab7l, dKj⟩ :=
    ab7g hd aad auY heR
      j hj hji hjR lW hdisjoint q hq v hqv zW (fun i => (hhom i).some)
      aal e5c.le aam hR e3C
  refine ⟨oF, n, j, alb, gYm, dKi, rs7, e45, ?_, hdisjoint, ?_, G, ab7l, dKj⟩
  · intro s
    simp_rw [himage, rs7]
    exact hT s
  · intro i
    refine ⟨hj i, hji i, lW i, ?_⟩
    obtain ⟨aeY, aPB, awi, bov, c, hc, heq, awT⟩ := halt i
    have oA (z : Ann) : q5 oF (j i z) =
        bw4 aeY awi (theta i.1) (c z) := by
      rw [hvalue, heq]
      rfl
    exact ⟨aeY, aPB, awi, bov, c, hc, oA,
      awT.installed oF oA⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab4f
    (x y : V2) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
    ∃ (param : ℝ → V2) (k : C(unitInterval, V2)),
      fF param (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, param t = k t) ∧ Topology.IsEmbedding k ∧
      k 0 = x ∧ k 1 = y ∧ range k ⊆ D ∧
      (∀ t, k t ∈ Q ↔ t = 0 ∨ t = 1) := by
  have hxnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  have cRs : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hy
  let param : ℝ → V2 := fun t => max (1 - 2 * t) 0 • x + max (2 * t - 1) 0 • y
  have hleft (t : ℝ) (ht : t ≤ 1 / 2) : param t = (1 - 2 * t) • x := by
    simp only [param, max_eq_left (by linarith : 0 ≤ 1 - 2 * t),
      max_eq_right (by linarith : 2 * t - 1 ≤ 0), zero_smul, add_zero]
  have hright (t : ℝ) (ht : 1 / 2 ≤ t) : param t = (2 * t - 1) • y := by
    simp only [param, max_eq_right (by linarith : 1 - 2 * t ≤ 0),
      max_eq_left (by linarith : 0 ≤ 2 * t - 1), zero_smul, zero_add]
  have hnorm (t : ℝ) : ‖param t‖ = |1 - 2 * t| := by
    rcases le_total t (1 / 2) with ht | ht
    · rw [hleft t ht, norm_smul, hxnorm, mul_one, Real.norm_eq_abs]
    · rw [hright t ht, norm_smul, cRs, mul_one, Real.norm_eq_abs]
      have hh : 2 * t - 1 = -(1 - 2 * t) := by ring
      rw [hh, abs_neg]
  have hinj : Function.Injective param := by
    intro s t hst
    have hn := congrArg norm hst
    rw [hnorm, hnorm] at hn
    rcases le_total s (1 / 2) with hs | hs <;>
      rcases le_total t (1 / 2) with ht | ht
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * s),
        abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * t)] at hn
      linarith
    · rw [hleft s hs, hright t ht] at hst
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * s),
        abs_of_nonpos (by linarith : 1 - 2 * t ≤ 0)] at hn
      by_cases hz : 1 - 2 * s = 0
      · linarith
      · have hcoef : 2 * t - 1 = 1 - 2 * s := by linarith
        rw [hcoef] at hst
        exact False.elim (hne ((smul_right_injective V2 hz) hst))
    · rw [hright s hs, hleft t ht] at hst
      rw [abs_of_nonpos (by linarith : 1 - 2 * s ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * t)] at hn
      by_cases hz : 1 - 2 * t = 0
      · linarith
      · have hcoef : 2 * s - 1 = 1 - 2 * t := by linarith
        rw [hcoef] at hst
        exact False.elim (hne ((smul_right_injective V2 hz) hst).symm)
    · rw [abs_of_nonpos (by linarith : 1 - 2 * s ≤ 0),
        abs_of_nonpos (by linarith : 1 - 2 * t ≤ 0)] at hn
      linarith
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hconst (r : ℝ) : fF (fun _ : ℝ => r) (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKI, K.wY (ContinuousAffineMap.const ℝ ℝ r)⟩
  have hid : fF (fun t : ℝ => t) (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKI, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have ckE : fF (fun t : ℝ => 2 * t) (Icc (0 : ℝ) 1) :=
    hid.postcomp ((2 : ℝ) • ContinuousAffineMap.id ℝ ℝ)
  have hL := (((hconst 1).sub ckE).max (hconst 0)).postcomp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight x).toContinuousAffineMap
  have hU := ((ckE.sub (hconst 1)).max (hconst 0)).postcomp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight y).toContinuousAffineMap
  have hPL : fF param (Icc (0 : ℝ) 1) := hL.add hU
  let k : C(unitInterval, V2) := ⟨fun t => param t, hPL.continuousOn.domRestrict⟩
  refine ⟨param, k, hPL, fun _ => rfl,
    k.continuous.isClosedEmbedding (fun s t hst => Subtype.ext (hinj hst)) |>.isEmbedding,
    ?_, ?_, ?_, ?_⟩
  · change param 0 = x
    rw [hleft 0 (by norm_num)]
    simp
  · change param 1 = y
    rw [hright 1 (by norm_num)]
    norm_num
  · rintro _ ⟨t, rfl⟩
    change dist (param t) 0 ≤ 1
    rw [dist_zero_right, hnorm, abs_le]
    constructor <;> linarith [t.property.1, t.property.2]
  · intro t
    rw [mem_sphere, dist_zero_right]
    change ‖param t‖ = 1 ↔ _
    rw [hnorm, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (ht | ht)
      · exact Or.inl (Subtype.ext (by change (t : ℝ) = 0; linarith))
      · exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))
    · rintro (rfl | rfl) <;> norm_num
private theorem rrA
    (f : C(unitInterval, C0)) {cut a b : ℝ} (ha : cut < a) (hb : b < cut + p)
    (hf : ∀ t, f t ∈ AddCircle.nV p a b) :
    ∃ n : C(unitInterval, ℝ), (∀ t, n t ∈ Icc a b) ∧
      (∀ t, (n t : C0) = f t) ∧ ∀ s t, f s = f t → n s = n t := by
  let A := AddCircle.openPartialHomeomorphCoe p cut
  have hsource {r : ℝ} (hr : r ∈ Icc a b) : r ∈ A.source :=
    ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
  have htarget (t : unitInterval) : f t ∈ A.target := by
    obtain ⟨r, hr, hrt⟩ := hf t
    rw [← hrt]
    exact A.map_source (hsource hr)
  let n : C(unitInterval, ℝ) :=
    ⟨fun t => A.symm (f t), A.continuousOn_symm.comp_continuous f.continuous htarget⟩
  refine ⟨n, ?_, fun t => A.right_inv (htarget t), ?_⟩
  · intro t
    obtain ⟨r, hr, hrt⟩ := hf t
    change A.symm (f t) ∈ Icc a b
    rw [← hrt]
    change A.symm (A r) ∈ Icc a b
    rw [A.left_inv (hsource hr)]
    exact hr
  · intro s t hst
    exact congrArg A.symm hst
theorem rrB
    (u : C(unitInterval, X0)) (hu : u 0 = u 1)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (ha : aZj < a) (hb : b < aZj + p)
    (fO : ∀ t, (Q0 (u t)).2 ∈ AddCircle.nV p alpha beta)
    (kJ : ∀ t, (Q0 (u t)).1.2 ∈ AddCircle.nV p a b)
    (theta : C0) (apq : ∀ t, (Q0 (u t)).1.1 = theta) :
    ∃ F : u.HomotopyRel (ContinuousMap.const unitInterval (u 0)) ({0, 1} : Set unitInterval),
      ∀ s t, (Q0 (F (s, t))).1.1 = theta ∧
        (Q0 (F (s, t))).2 ∈ AddCircle.nV p alpha beta ∧
        (Q0 (F (s, t))).1.2 ∈ AddCircle.nV p a b := by
  let f : C(unitInterval, C0) := ⟨fun t => (Q0 (u t)).2, by fun_prop⟩
  let g : C(unitInterval, C0) := ⟨fun t => (Q0 (u t)).1.2, by fun_prop⟩
  obtain ⟨n, hn, hnf, ab4g⟩ := rrA f aal aam fO
  obtain ⟨m, hm, hmg, ab4h⟩ := rrA g ha hb kJ
  have ab4i : n 0 = n 1 := ab4g 0 1 (congrArg (fun x => (Q0 x).2) hu)
  have ab4j : m 0 = m 1 := ab4h 0 1 (congrArg (fun x => (Q0 x).1.2) hu)
  let mix (v : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
    (1 - (s : ℝ)) * v t + (s : ℝ) * v 0
  let G : C(unitInterval × unitInterval, X0) :=
    ⟨fun st => (Q0).symm ((theta, ((mix m st.1 st.2 : ℝ) : C0)),
      ((mix n st.1 st.2 : ℝ) : C0)), by dsimp [mix]; fun_prop⟩
  have hG (s t : unitInterval) : Q0 (G (s, t)) =
      ((theta, ((mix m s t : ℝ) : C0)), ((mix n s t : ℝ) : C0)) :=
    (Q0).apply_symm_apply _
  have jU (t : unitInterval) :
      ((theta, (m t : C0)), (n t : C0)) = Q0 (u t) := by
    rw [hnf, hmg]
    exact Prod.ext (Prod.ext (apq t).symm rfl) rfl
  have hzero (t : unitInterval) : G (0, t) = u t := by
    apply (Q0).injective
    rw [hG]
    simpa only [mix, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero] using jU t
  have hone (t : unitInterval) : G (1, t) = u 0 := by
    apply (Q0).injective
    rw [hG]
    simpa only [mix, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] using jU 0
  have nT (s t : unitInterval) (ht : t = 0 ∨ t = 1) : G (s, t) = u t := by
    apply (Q0).injective
    rw [hG]
    have ab4k : mix n s t = n t := by
      rcases ht with rfl | rfl
      · dsimp [mix]; ring
      · dsimp [mix]; rw [ab4i]; ring
    have kp4 : mix m s t = m t := by
      rcases ht with rfl | rfl
      · dsimp [mix]; ring
      · dsimp [mix]; rw [ab4j]; ring
    rw [ab4k, kp4]
    exact jU t
  let F : u.HomotopyRel (ContinuousMap.const unitInterval (u 0))
      ({0, 1} : Set unitInterval) := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hzero
    map_one_left := hone
    prop' := by
      intro s t ht
      exact nT s t (by simpa only [mem_insert_iff, mem_singleton_iff] using ht) }
  refine ⟨F, ?_⟩
  intro s t
  change (Q0 (G (s, t))).1.1 = theta ∧
    (Q0 (G (s, t))).2 ∈ AddCircle.nV p alpha beta ∧
    (Q0 (G (s, t))).1.2 ∈ AddCircle.nV p a b
  rw [hG]
  refine ⟨rfl, ⟨mix n s t, ?_, rfl⟩, ⟨mix m s t, ?_, rfl⟩⟩
  · exact (convex_Icc alpha beta) (hn t) (hn 0)
      (by linarith [s.property.2]) s.property.1 (by ring)
  · exact (convex_Icc a b) (hm t) (hm 0)
      (by linarith [s.property.2]) s.property.1 (by ring)
theorem ab4l
    {ι : Type*} {e : ι → Qb X0 V3}
    (phi : C(H0, H0)) {R S : Set X0} (bYx : IsClosed R) (hS : S ⊆ R)
    (H : D ≃ₜ S) (j : V2 → X0) (hj : e5 e j D)
    (hJ : ∀ z : D, j z = (H z : X0))
    (kZ : ∀ z : D, (H z : X0) ∈ frontier R ↔ (z : V2) ∈ Q)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (ha : aZj < a) (hb : b < aZj + p)
    (fO : ∀ z ∈ D, rG phi (j z) ∈
      AddCircle.nV p alpha beta)
    (kJ : ∀ z ∈ D, wM phi (j z) ∈
      AddCircle.nV p a b)
    (theta : C0) (apq : ∀ z ∈ D, aau phi (j z) = theta)
    (x y : V2) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y)
    (heq : q5 phi (j x) = q5 phi (j y)) :
    ∃ (param : ℝ → V2) (k : C(unitInterval, X0)),
      fF param (Icc (0 : ℝ) 1) ∧
      e5 e (j ∘ param) (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, param t ∈ D ∧ j (param t) = k t) ∧
      Topology.IsEmbedding k ∧ k 0 = j x ∧ k 1 = j y ∧ k 0 ≠ k 1 ∧
      range k ⊆ S ∧ (∀ t, k t ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
      (∀ t, k t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1) ∧
      ∃ F : ((q5 phi).comp k).HomotopyRel
          (ContinuousMap.const unitInterval (q5 phi (j x)))
          ({0, 1} : Set unitInterval),
        ∀ s t, (Q0 (F (s, t))).1.1 = theta ∧
          (Q0 (F (s, t))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (F (s, t))).1.2 ∈ AddCircle.nV p a b := by
  obtain ⟨param, arc, e4F, u7, afn, hzero, hone, hD, lW⟩ :=
    ab4f x y hx hy hne
  let gYk : C(unitInterval, D) :=
    ⟨fun t => ⟨arc t, hD (mem_range_self t)⟩, arc.continuous.subtype_mk _⟩
  let k : C(unitInterval, X0) := ⟨fun t => (H (gYk t) : X0), by fun_prop⟩
  have i0H (t : unitInterval) : param t ∈ D := by
    rw [u7]
    exact hD (mem_range_self t)
  have hkv (t : unitInterval) : j (param t) = k t := by
    rw [u7]
    exact hJ (gYk t)
  have hk0 : k 0 = j x := by
    rw [← hkv, u7, hzero]
  have hk1 : k 1 = j y := by
    rw [← hkv, u7, hone]
  have i0I : e5 e (j ∘ param) (Icc (0 : ℝ) 1) := by
    have ab4m := e4F
    obtain ⟨K, hK, hKI, _⟩ := e4F
    have hmap : MapsTo param K.space D := by
      intro t ht
      exact i0H ⟨t, hKI.subset ht⟩
    have hh := hj.afH K hK
      (hKI.symm ▸ ab4m) hmap
    simpa only [hKI] using hh
  have cLy : Topology.IsEmbedding k := by
    have mwI : Topology.IsEmbedding gYk :=
      gYk.continuous.isClosedEmbedding
        (fun _ _ hst => afn.injective (congrArg Subtype.val hst)) |>.isEmbedding
    exact (Topology.IsEmbedding.subtypeVal.comp H.isEmbedding).comp mwI
  have hkS : range k ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact (H (gYk t)).property
  have bbt (t : unitInterval) : k t ∈ frontier R ↔ t = 0 ∨ t = 1 :=
    (kZ (gYk t)).trans (lW t)
  have bFi (t : unitInterval) : k t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1 := by
    have hmem := hS (hkS (mem_range_self t))
    have hf : k t ∈ frontier R ↔ k t ∉ interior R := by
      rw [bYx.frontier_eq]
      exact and_iff_right hmem
    rw [← not_or, ← bbt, hf, not_not]
  let u := (q5 phi).comp k
  have hu : u 0 = u 1 := by
    change q5 phi (k 0) = q5 phi (k 1)
    rw [hk0, hk1]
    exact heq
  have ab4n (t : unitInterval) : (Q0 (u t)).2 ∈
      AddCircle.nV p alpha beta := by
    change (Q0 (q5 phi (k t))).2 ∈ _
    rw [← hkv]
    exact fO (param t) (i0H t)
  have ab4o (t : unitInterval) : (Q0 (u t)).1.2 ∈
      AddCircle.nV p a b := by
    change (Q0 (q5 phi (k t))).1.2 ∈ _
    rw [← hkv, ← bnI]
    exact kJ (param t) (i0H t)
  have ab4p (t : unitInterval) : (Q0 (u t)).1.1 = theta := by
    change (Q0 (q5 phi (k t))).1.1 = _
    rw [← hkv, ← bBy]
    exact apq (param t) (i0H t)
  obtain ⟨F, hF⟩ := rrB u hu
    aal aam ha hb ab4n ab4o theta ab4p
  have hconst : ContinuousMap.const unitInterval (u 0) =
      ContinuousMap.const unitInterval (q5 phi (j x)) := by
    congr 1
    exact congrArg (q5 phi) hk0
  refine ⟨param, k, e4F, i0I, fun t => ⟨i0H t, hkv t⟩, cLy,
    hk0, hk1, fun hh => zero_ne_one (cLy.injective hh), hkS, bbt, bFi,
    F.cast rfl hconst, ?_⟩
  exact hF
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
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
theorem ab34
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    (j : ℝ × ℝ → X0) (hj : j '' Ann ⊆ frontier R)
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c)
    (aeY awi : ℝ) (theta : C0)
    (hvalue : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ t ∈ ({a, b} : Set ℝ), bVg e R phi (t : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        wM psi = wM phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        (∀ side : Bool,
          let N := R ∩ aau psi ⁻¹'
            AddCircle.nV p (if side then b else a) (if side then a + p else b)
          j3 e N ∧ frontier N = (N ∩ frontier R) ∪
            ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
              (R ∩ aau psi ⁻¹' {(b : C0)})) ∧
          ∀ t ∈ ({a, b} : Set ℝ),
            ∃ hSN : R ∩ aau psi ⁻¹' {(t : C0)} ⊆ N,
              ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
        (∀ t ∈ ({a, b} : Set ℝ),
          let S := R ∩ aau psi ⁻¹' {(t : C0)}
          S.Nonempty ∧ ∀ x : S,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x)) ∧
        ∀ xi : C0, (frontier R ∩ aau psi ⁻¹' {xi}).Nonempty := by
  have fq := ab3P
    phi j hj c hc aeY awi theta hvalue
  obtain ⟨a, ha, b, hb, hreg, aJO⟩ :=
    ab30 e d hd phi jw heR
  obtain ⟨he, hf⟩ := aJO (a, b) (Or.inl rfl)
  obtain ⟨psi, A, hA, hAR, nT, fO, kJ, aad, aXE, auY, b3G, ahw, hinj⟩ :=
    ab38 e d hd phi jw F0 heR
      (by linarith [ha.1]) (by linarith [ha.2, hb.1]) (by linarith [hb.2])
      he (aJO (b, a + p) (Or.inr rfl)).1 hf hreg (fun t _ => fq t)
  refine ⟨a, ha, b, hb, hreg, psi, A, hA, hAR, nT, fO, kJ,
    aad, aXE, auY, b3G, ahw, hinj, ?_⟩
  intro xi
  obtain ⟨x, hx, hqx⟩ := fq xi
  refine ⟨x, hx, ?_⟩
  change aau psi x = xi
  rw [bBy, nT x (fun h => hx.2 (hAR h))]
  exact hqx
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr.cp2
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
variable {α β : Type*} {e : α → Qb X V3}
  {d : β → Qb X V3} {phi : C(H, H)}
  {M : eEn e d phi} {uv : ℝ × ℝ} (m : cp2 M uv)
noncomputable def ejn :
    (Q × C) ≃ₜ frontier (wQ M.eta uv.1 uv.2) :=
  (c5V uv.1 uv.2 m.ordered m.short).trans m.cE9.symm
noncomputable def cWR (z : V2 × ℝ) : X := by
  classical
  exact if hz : z.1 ∈ Q then
    (m.ejn (⟨z.1, hz⟩, (z.2 : C)) : X) else 0
theorem d0d (z : V2) (hz : z ∈ Q) (t : ℝ) :
    m.cWR (z, t) =
      (m.ejn (⟨z, hz⟩, (t : C)) : X) := by
  classical
  simp only [cWR, dif_pos hz]
theorem abVL (z : V2) (hz : z ∈ Q) (t : ℝ) :
    m.cWR (z, t) ∈ frontier (wQ M.eta uv.1 uv.2) := by
  rw [m.d0d z hz t]
  exact (m.ejn (⟨z, hz⟩, (t : C))).property
theorem ko6 (J : Set ℝ)
    (x : frontier (wQ M.eta uv.1 uv.2)) :
    (x : X) ∈ m.cWR '' (Q ×ˢ J) ↔
      (m.ejn.symm x).2 ∈ (fun t : ℝ => (t : C)) '' J := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    rw [m.d0d z.1 hz.1 z.2] at hzx
    have heq : m.ejn (⟨z.1, hz.1⟩, (z.2 : C)) = x :=
      Subtype.ext hzx
    refine ⟨z.2, hz.2, ?_⟩
    rw [← heq, Homeomorph.symm_apply_apply]
  · rintro ⟨t, ht, htx⟩
    let z := m.ejn.symm x
    refine ⟨((z.1 : V2), t), ⟨z.1.property, ht⟩, ?_⟩
    rw [m.d0d (z.1 : V2) z.1.property t]
    change (m.ejn (z.1, (t : C)) : X) = x
    change (t : C) = z.2 at htx
    rw [htx, Prod.eta]
    exact congrArg Subtype.val (m.ejn.apply_symm_apply x)
theorem abVM (z : Q ×ˢ I) :
    m.cWR z = m.iZF z := by
  rw [m.d0d z.val.1 z.property.1 z.val.2, ← m.rE_exact z]
  change (m.cE9.symm
    (c5V uv.1 uv.2 m.ordered m.short
      (⟨z.val.1, z.property.1⟩, (z.val.2 : C))) : X) =
    (m.cE9.symm ⟨cdo uv.1 uv.2 z, _⟩ : X)
  apply congrArg Subtype.val
  apply congrArg m.cE9.symm
  apply Subtype.ext
  exact (fx3 uv.1 uv.2 m.ordered m.short
    ⟨z.val.1, z.property.1⟩ z.val.2).symm
theorem gXH (z : V2) (hz : z ∈ Q) (t : ℝ) (ht : t ∈ I) :
    m.product.map (z, t) = m.cWR (z, m.width * t) := by
  rw [m.rnX z hz t ht]
  have hw : m.width * t ∈ I := by
    have hlo := mul_le_mul_of_nonneg_left ht.1 m.anr.le
    have hhi := mul_le_mul_of_nonneg_left ht.2 m.anr.le
    constructor <;> nlinarith [m.a7g]
  exact (m.abVM ⟨(z, m.width * t), hz, hw⟩).symm
theorem abVN :
    frontier (wQ M.eta uv.1 uv.2) ∩ m.product.acw =
      m.cWR '' (Q ×ˢ Ioo (-(m.width / 2)) (m.width / 2)) := by
  rw [m.product.rnY]
  have hI : Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ I :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.1, m.width * z.2), ⟨hz.1, ?_, ?_⟩,
      (m.gXH z.1 hz.1 z.2 (hI hz.2)).symm⟩
    · nlinarith [mul_lt_mul_of_pos_left hz.2.1 m.anr]
    · nlinarith [mul_lt_mul_of_pos_left hz.2.2 m.anr]
  · rintro ⟨z, hz, rfl⟩
    have ht : z.2 / m.width ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      constructor
      · apply (lt_div_iff₀ m.anr).mpr
        linarith [hz.2.1]
      · apply (div_lt_iff₀ m.anr).mpr
        linarith [hz.2.2]
    refine ⟨(z.1, z.2 / m.width), ⟨hz.1, ht⟩, ?_⟩
    rw [m.gXH z.1 hz.1 _ (hI ht),
      mul_div_cancel₀ _ m.anr.ne']
theorem abVO :
    InjOn m.cWR (Q ×ˢ Icc (m.width / 2) (p - m.width / 2)) := by
  intro z hz w hw hzw
  rw [m.d0d z.1 hz.1 z.2,
    m.d0d w.1 hw.1 w.2] at hzw
  have heq := m.ejn.injective (Subtype.ext hzw)
  exact Prod.ext (congrArg (fun x : Q × C => (x.1 : V2)) heq)
    (AddCircle.rnZ (by linarith [m.anr]) hz.2 hw.2
      (congrArg Prod.snd heq))
theorem abVP :
    m.cWR '' (Q ×ˢ Icc (m.width / 2) (p - m.width / 2)) =
      frontier (wQ M.eta uv.1 uv.2) \ m.product.acw := by
  have afn := @AddCircle.rn0 p _ (m.width / 2)
    (by linarith [m.anr] : 0 < m.width / 2)
    (by norm_num; linarith [m.a7g] : m.width / 2 < p / 2)
  have hdiff : frontier (wQ M.eta uv.1 uv.2) \ m.product.acw =
      frontier (wQ M.eta uv.1 uv.2) \
        (frontier (wQ M.eta uv.1 uv.2) ∩ m.product.acw) := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hdiff, m.abVN]
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hxf : x ∈ frontier (wQ M.eta uv.1 uv.2) :=
      hzx ▸ m.abVL z.1 hz.1 z.2
    refine ⟨hxf, ?_⟩
    have bty := (m.ko6 _ ⟨x, hxf⟩).mp ⟨z, hz, hzx⟩
    rw [afn] at bty
    exact fun hopen => bty ((m.ko6 _ ⟨x, hxf⟩).mp hopen)
  · rintro ⟨hxf, hnot⟩
    apply (m.ko6 _ ⟨x, hxf⟩).mpr
    rw [afn]
    exact fun hopen => hnot ((m.ko6 _ ⟨x, hxf⟩).mpr hopen)
theorem abVQ (z : V2) (hz : z ∈ Q) :
    m.cWR (z, m.width / 2) = m.product.map (z, (1 / 2 : ℝ)) := by
  simpa only [mul_one_div] using
    (m.gXH z hz (1 / 2) (by norm_num)).symm
theorem abVR (z : V2) (hz : z ∈ Q) :
    m.cWR (z, p - m.width / 2) = m.product.map (z, -(1 / 2 : ℝ)) := by
  rw [m.d0d z hz (p - m.width / 2),
    AddCircle.rn1, ← m.d0d z hz (-(m.width / 2))]
  simpa only [mul_neg, mul_one_div] using
    (m.gXH z hz (-(1 / 2)) (by norm_num)).symm
end PoincareMT.aY.acr.cp2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acvE
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R : Set X} (F : Bool → Set X)
    (hR : Qf R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true))
    {H T : Set P2} (hH : c8 P2 H (frontier H))
    (hT : c8 P2 T (frontier T)) (hHT : H ⊆ interior T)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hJs : J.space = T \ interior H)
    {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g J.space)
    (hfi : InjOn f J.space) (hgi : InjOn g J.space)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g J.space R)
    (hfp : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H)
    (hgp : ∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H)
    (aZ8 : ∀ x ∈ J.space, f x ∈ F false ↔ x ∈ frontier H)
    (a5U : ∀ x ∈ J.space, g x ∈ F false ↔ x ∈ frontier H)
    (e3Q : MapsTo f (J.space ∩ frontier T) (F true))
    (acvJ : MapsTo g (J.space ∩ frontier T) (F true))
    (p : X) (hpoint : ((f '' J.space) ∩ (g '' J.space)) ∩ F false = {p})
    (nZ : ∀ x : (J.space ∩ g ⁻¹' (f '' J.space) : Set P2),
      ∃ y : (J.space ∩ g ⁻¹' (f '' J.space) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier T ∪ frontier H)
    (fq : ∀ x ∈ J.space, f x ∈ g '' J.space → f x ∈ frontier R →
      ∃ B : aes e (f '' J.space) (g '' J.space) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space, f x ∈ g '' J.space → f x ∈ interior R →
      Nonempty (aes e (f '' J.space) (g '' J.space) (f x) false)) :
    (∀ x : (J.space ∩ g ⁻¹' (f '' J.space) : Set P2),
      ∃ y : (J.space ∩ g ⁻¹' (f '' J.space) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier H) ∨
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧ MapsTo k J.space R ∧
      EqOn k f (J.space ∩ frontier H) ∧ MapsTo k (J.space ∩ frontier T) (F true) ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ frontier T ∪ frontier H) ∧
      (∀ x ∈ J.space, k x ∈ F false ↔ x ∈ frontier H) ∧
      ((k '' J.space) ∩ (g '' J.space)) ∩ F false = {p} ∧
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
  let rim := frontier H ∪ frontier T
  have apy : ∀ x ∈ J.space, ∀ y ∈ J.space, f x = g y → (x ∈ rim ↔ y ∈ rim) := by
    intro x hx y hy hxy
    change x ∈ frontier H ∪ frontier T ↔ y ∈ frontier H ∪ frontier T
    rw [union_comm (frontier H), ← hfp x hx, ← hgp y hy, hxy]
  have hbg : ∀ y ∈ J.space ∩ rim, g y ∈ f '' J.space →
      Nonempty (aes e (f '' J.space) (g '' J.space) (g y) true) := by
    intro y hy hgf
    obtain ⟨x, hx, hxy⟩ := hgf
    have auv : g y ∈ frontier R := (hgp y hy.1).mpr (by
      simpa only [rim, union_comm] using hy.2)
    obtain ⟨B, _, _⟩ := fq x hx ⟨y, hy.1, hxy.symm⟩ (hxy.symm ▸ auv)
    exact hxy ▸ ⟨B⟩
  have hig : ∀ y ∈ J.space \ rim, g y ∈ f '' J.space →
      Nonempty (aes e (f '' J.space) (g '' J.space) (g y) false) := by
    intro y hy hgf
    obtain ⟨x, hx, hxy⟩ := hgf
    have aB5 : g y ∈ interior R := by
      by_contra hn
      have auv : g y ∈ frontier R := ⟨subset_closure (hgR hy.1), hn⟩
      exact hy.2 (by simpa only [rim, union_comm] using (hgp y hy.1).mp auv)
    obtain ⟨B⟩ := hinterior x hx ⟨y, hy.1, hxy.symm⟩ (hxy.symm ▸ aB5)
    exact hxy ▸ ⟨B⟩
  obtain ⟨⟨C'⟩, ⟨D'⟩⟩ := keY he.compatible
    J J hJ hJ hf hg hfi hgi rim rim apy hbg hig
  have C : aIt (T \ interior H) (T \ interior H) f g rim := hJs ▸ C'
  have D : aIt (T \ interior H) (T \ interior H) g f rim := hJs ▸ D'
  by_cases aqe : ∃ i, Disjoint (C.pieces i) (frontier H)
  · obtain ⟨a, ha⟩ := acvK hgi a5U p hpoint
    have fO : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H))) ∩ frontier H = {a} := by
      simpa only [hJs] using ha
    have auI : ∀ x ∈ J.space, ∀ y ∈ J.space, f x = g y →
        (x ∈ frontier H ↔ y ∈ frontier H) := by
      intro x hx y hy hxy
      rw [← aZ8 x hx, ← a5U y hy, hxy]
    have ddL : ∀ x : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
        ∃ y : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
          ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier H ∪ frontier T := by
      have hh := nZ
      rw [hJs] at hh
      simpa only [union_comm] using hh
    obtain ⟨k, hk, hki, hkR, hkH, hkF, aRx, cwq, cpk, dgC, hkb, hki'⟩ :=
      acu4 hR he (hF true) aRc hH hT hHT J hJ hJs
        hf hg hfi hgi hfR hgR hfp hgp e3Q acvJ auI C D a fO ddL
        aqe fq hinterior
    have dij := acvL (hF false) bt9 aRx hkH hkF aZ8
    have dKs := (acvM hkH aZ8 dij).trans hpoint
    exact Or.inr ⟨k, hk, hki, hkR, hkH, hkF, aRx, dij, dKs,
      cwq, cpk, dgC, hkb, hki'⟩
  · apply Or.inl
    rw [hJs]
    exact C.acvN aqe
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
def gY7 (r δ : ℝ) (reverse : Bool) : P2 →ᴬ[ℝ] P2 :=
  ((sign reverse*(r-δ)) •
    ((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ P2 1)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
theorem gZa (r δ : ℝ) (b : Bool) (p : P2) :
    gY7 r δ b p = (sign b*((r-δ)*(2*p.1-1)),p.2) := by
  apply Prod.ext
  · change (sign b*(r-δ))*(2*p.1-1) = _
    ring
  · rfl
theorem ryz {r δ : ℝ} (hδr : δ < r) (b : Bool) :
    BijOn (gY7 r δ b) Rect (dvB r δ) := by
  have ha : 0 < r-δ := sub_pos.mpr hδr
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [gZa]
    refine ⟨?_,hp.2⟩
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    all_goals constructor <;> nlinarith [hp.1.1,hp.1.2]
  · intro p hp q hq h
    rw [gZa,gZa] at h
    have ht := congrArg Prod.snd h
    have hx := congrArg (fun z : P2 => sign b*z.1) h
    simp only [ejX] at hx
    have hx' := mul_left_cancel₀ ha.ne' hx
    exact Prod.ext (by linarith) ht
  · intro p hp
    let x := (sign b*p.1/(r-δ)+1)/2
    have hsign : -(r-δ) ≤ sign b*p.1 ∧ sign b*p.1 ≤ r-δ := by
      cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
      all_goals constructor <;> linarith [hp.1.1,hp.1.2]
    have hquot : -1 ≤ sign b*p.1/(r-δ) ∧ sign b*p.1/(r-δ) ≤ 1 := by
      exact ⟨(le_div_iff₀ ha).mpr (by linarith [hsign.1]),
        (div_le_iff₀ ha).mpr (by linarith [hsign.2])⟩
    refine ⟨(x,p.2),⟨⟨by dsimp [x]; linarith [hquot.1],
      by dsimp [x]; linarith [hquot.2]⟩,hp.2⟩,?_⟩
    rw [gZa]
    apply Prod.ext
    · change sign b*((r-δ)*(2*x-1)) = p.1
      have hx : 2*x-1 = sign b*p.1/(r-δ) := by dsimp [x]; ring
      rw [hx,mul_div_cancel₀ _ ha.ne',ejX]
    · rfl
theorem acoL (r δ : ℝ) (b : Bool) :
    fF (gY7 r δ b) Rect := by
  obtain ⟨K,hK,hKs,_⟩ := aBM.i1V
  exact ⟨K,hK,hKs,K.wY (gY7 r δ b)⟩
def cM6 : P2 →ᴬ[ℝ] P2 :=
  (ContinuousAffineMap.const ℝ P2 1 -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
@[simp] theorem ryA (p : P2) :
    cM6 p = (1-p.1,p.2) := rfl
theorem nez : BijOn cM6 Rect Rect := by
  have hmap : MapsTo cM6 Rect Rect := by
    intro p hp
    exact ⟨⟨by change 0 ≤ 1-p.1; linarith [hp.1.2],
      by change 1-p.1 ≤ 1; linarith [hp.1.1]⟩,hp.2⟩
  have hinv (p : P2) : cM6 (cM6 p) = p := by
    simp
  exact ⟨hmap,fun p _ q _ h => by
    simpa only [hinv] using congrArg cM6 h,
    fun p hp => ⟨cM6 p,hmap hp,hinv p⟩⟩
theorem rzn : fF cM6 Rect := by
  obtain ⟨K,hK,hKs,_⟩ := aBM.i1V
  exact ⟨K,hK,hKs,K.wY cM6⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem krV {f : P2 → X}
    (hf : e5 e f Rect) (hi : InjOn f Rect) :
    e5 e (f ∘ cM6) Rect ∧
      InjOn (f ∘ cM6) Rect ∧
      (f ∘ cM6) '' Rect = f '' Rect := by
  have hbij := nez
  obtain ⟨K,hK,hKs,_⟩ := rzn
  refine ⟨?_,hi.comp hbij.2.1 hbij.1,?_⟩
  · exact hKs ▸ hf.afH K hK
      (hKs.symm ▸ rzn) (fun p hp => hbij.1 (hKs.subset hp))
  · rw [image_comp,hbij.image_eq]
def cjw (U : af0 e R W S T C D f₀ f₁)
    (r δ : ℝ) (i : Bool × Bool) (reverse : Bool) : P2 → X :=
  d0E U r i ∘ gY7 r δ reverse
theorem ney (U : af0 e R W S T C D f₀ f₁)
    (hR : Qf R) (he : j3 e R)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1)
    (i : Bool × Bool) (b : Bool) :
    e5 e (cjw U r δ i b) Rect ∧
      IsEmbedding (fun p : Rect => cjw U r δ i b p) ∧
      cjw U r δ i b '' Rect = U.map '' panel r δ i ∧
      ∀ p ∈ Rect, cjw U r δ i b p ∈ frontier R ↔ p.2=0 ∨ p.2=1 := by
  obtain ⟨hP,hPi,_,_,cW,himage⟩ := aclO U hR he hδ hδr hr1 i
  have hbij := ryz hδr b
  have hc := acoL r δ b
  have hc' := hc
  obtain ⟨K,hK,hKs,_⟩ := hc'
  have hPL : e5 e (cjw U r δ i b) Rect :=
    hKs ▸ hP.afH K hK (hKs.symm ▸ hc)
      (fun p hp => hbij.1 (hKs.subset hp))
  let : CompactSpace Rect := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hPL,?_,?_,?_⟩
  · apply (hPL.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro p q hpq
    have heq := congrArg Subtype.val (hPi.injective
      (a₁ := ⟨_,hbij.1 p.property⟩) (a₂ := ⟨_,hbij.1 q.property⟩) hpq)
    exact Subtype.ext (hbij.2.1 p.property q.property heq)
  · change (_ ∘ _) '' _ = _
    rw [image_comp,hbij.image_eq,himage]
  · intro p hp
    exact cW _ (hbij.1 hp)
end PoincareMT.aY.dO.Annuli.bsa
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aht
open aef aAr
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem kre
    (U : af0 e R W Ann Ann C D f₀ f₁)
    (r : ℝ) (j b : Bool) (t : ℝ) :
    (U.map ∘ bus r) (aIu j (t,sign b)) =
      a2n U r (b, if j then !b else b) (0,t) := by
  cases j <;> cases b <;>
    simp [aIu,fwz,
      a2n,bEl,sign]
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
private def cxs : P2 →ᴬ[ℝ] P2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    (ContinuousAffineMap.const ℝ P2 1 -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
private theorem krf (p : P2) :
    cxs p = (p.1, 1 - p.2) := rfl
private theorem i1W :
    Function.Involutive cxs := by
  intro p
  ext <;> simp [krf]
private theorem fyz : MapsTo cxs Rect Rect := by
  rintro p ⟨hp, ht⟩
  exact ⟨hp, by constructor <;> dsimp [krf] <;>
    linarith [ht.1, ht.2]⟩
private def acjf : P2 ≃ₜ P2 where
  toFun := cxs
  invFun := cxs
  left_inv := i1W
  right_inv := i1W
  continuous_toFun := cxs.continuous
  continuous_invFun := cxs.continuous
private theorem rxd : cxs '' Rect = Rect :=
  Subset.antisymm (image_subset_iff.mpr fyz)
    (fun p hp => ⟨cxs p, fyz hp,
      i1W p⟩)
private theorem rxe :
    cxs '' frontier Rect = frontier Rect := by
  have h := acjf.image_frontier Rect
  change cxs '' frontier Rect = frontier (cxs '' Rect) at h
  rwa [rxd] at h
private theorem acjg (p : P2) :
    cxs p ∈ frontier Rect ↔ p ∈ frontier Rect := by
  nth_rw 1 [← rxe]
  exact i1W.injective.mem_set_image
private theorem acjh :
    fF cxs Rect := by
  have h := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).prod
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := h
  exact ⟨K, hK, hKs, K.wY cxs⟩
theorem dKp.rw9
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R Q : Set X} {center : Set P2}
    {c : P2 → P2} {f : P2 → X} {τ : C3 → X}
    (M : dKp c f Q center)
    (hc : fF c source) (hci : InjOn c source)
    (hf : e5 e f Ann) (hfi : InjOn f Ann)
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (side : Bool) (hτ : InjOn τ iG)
    (hpre : Ann ∩ f ⁻¹' (τ '' iG) = c '' source)
    (aer : ∀ p ∈ source, f (c p) = τ (aIu side p)) :
    ∃ k : P2 → X, e5 e k Rect ∧
      IsEmbedding (fun p : Rect => k p) ∧ MapsTo k Rect Q ∧
      (∀ p ∈ Rect, k p ∈ frontier Q ↔ p ∈ frontier Rect) ∧
      k '' Rect = f '' M.carrier ∧ k '' frontier Rect = f '' frontier M.carrier ∧
      (∀ p ∈ Rect,
        (k p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (k p ∈ τ '' aht.arn 1 ↔ p.1 = 0 ∨ p.1 = 1)) ∧
      (∀ t ∈ I, k (0,t) = τ (aIu side (t,-1))) ∧
      (∀ t ∈ I, k (1,t) = τ (aIu side (t,1))) := by
  obtain ⟨k, hk, hki, hkQ, hkp, him, cW, _, _, _, _, aqU, hleft, hright⟩ :=
    M.aci7 hc hci hf hfi aBq side hτ hpre aer
  rcases M.gYV with horder | horder
  · refine ⟨k, hk, hki, hkQ, hkp, him, cW, aqU, ?_, ?_⟩
    · simpa only [horder.1, horder.2, mul_zero, mul_one, zero_add] using hleft
    · simpa only [horder.1, horder.2, mul_zero, mul_one, zero_add] using hright
  · have hPL : e5 e (k ∘ cxs) Rect := by
      obtain ⟨K, hK, hKs, q7⟩ := acjh
      exact hKs ▸ hk.afH K hK ⟨K, hK, rfl, q7⟩
        (fun p hp => fyz (hKs.subset hp))
    let : CompactSpace Rect := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hemb : IsEmbedding (fun p : Rect => (k ∘ cxs) p) := by
      apply (hPL.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
      intro p q hpq
      apply Subtype.ext
      apply i1W.injective
      exact congrArg Subtype.val (hki.injective
        (a₁ := ⟨cxs p, fyz p.property⟩)
        (a₂ := ⟨cxs q, fyz q.property⟩) hpq)
    refine ⟨k ∘ cxs, hPL, hemb, hkQ.comp fyz,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (hkp _ (fyz hp)).trans
        (acjg p)
    · rw [image_comp, rxd, him]
    · rw [image_comp, rxe, cW]
    · intro p hp
      have h := aqU _ (fyz hp)
      refine ⟨h.1.trans ?_, h.2⟩
      change (1 - p.2 = 0 ∨ 1 - p.2 = 1) ↔ p.2 = 0 ∨ p.2 = 1
      constructor <;> rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · intro t ht
      have ht' : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa only [Function.comp_apply, krf, horder.1, horder.2,
        mul_one, mul_zero, add_zero, sub_sub_cancel] using hleft (1-t) ht'
    · intro t ht
      have ht' : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa only [Function.comp_apply, krf, horder.1, horder.2,
        mul_one, mul_zero, add_zero, sub_sub_cancel] using hright (1-t) ht'
end PoincareMT.aY.dO.Annuli
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem qFI
    {M : Type u} [Qa M] [Qh cZ M] [T2Space M]
    (e : Qb M cZ)
    (he : Qc (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qc (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {K : Set M} (hK : Qf K) (hKs : K ⊆ e.source)
    (l7 : closure (interior K) = K)
    (c : Qb e8 M)
    (hc : Qc CylModel (𝓡 3) ∞ c c.source)
    (hci : Qc (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hcs : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hct : c.target ⊆ e.source)
    (cW : frontier K = range (fun z : aZ => c (z, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ 0 ≤ (c.symm y).2) :
    ∃ b : Qb cZ M,
      Metric.closedBall 0 1 ⊆ b.source ∧ b.target ⊆ e.source ∧
      Qc (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qc (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.closedBall 0 1 = K := by
  let L := e '' K
  have hL : Qf L := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hLt : L ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  have himage : e.IsImage K L := e.dUd hKs
  have hLi : interior L = e '' interior K := by
    have h := himage.interior.image_eq
    rw [inter_eq_right.mpr (interior_subset.trans hKs),
      inter_eq_right.mpr (interior_subset.trans hLt)] at h
    exact h.symm
  have drQ : closure (interior L) = L := by
    rw [hLi]
    obtain ⟨_, _, hclosure, _⟩ := e.fqD
      isOpen_interior (l7.symm ▸ hK) (l7.symm ▸ hKs)
    simpa only [l7] using hclosure
  have hLf : frontier L = e '' frontier K := by
    have h := himage.frontier.image_eq
    rw [inter_eq_right.mpr (hK.isClosed.frontier_subset.trans hKs),
      inter_eq_right.mpr (hL.isClosed.frontier_subset.trans hLt)] at h
    exact h.symm
  let j := c.trans e
  have hjs : univ ×ˢ Ioo (-δ) δ ⊆ j.source := by
    intro z hz
    exact ⟨hcs hz, hct (c.map_source (hcs hz))⟩
  have hjf : frontier L = range (fun z : aZ => j (z, 0)) := by
    rw [hLf, cW, ← range_comp]
    rfl
  have iGI (y : cZ) (hy : y ∈ j.target) :
      y ∈ L ↔ 0 ≤ (j.symm y).2 := by
    rw [← himage.symm_apply_mem_iff hy.1]
    exact kH _ hy.2
  obtain ⟨f, hfs, _, hf, hfi, hfL⟩ :=
    Poincare.Manifold.kG.qnq
      hL drQ j (he.comp (hc.mono inter_subset_left) inter_subset_right)
      (hci.comp (hei.mono inter_subset_left) inter_subset_right) hδ hjs hjf iGI
  let b := f.trans e.symm
  have hbs : Metric.closedBall (0 : cZ) 1 ⊆ b.source := by
    intro x hx
    refine ⟨hfs hx, hLt ?_⟩
    rw [← hfL]
    exact mem_image_of_mem f hx
  refine ⟨b, hbs, inter_subset_left,
    hei.comp (hf.mono inter_subset_left) inter_subset_right,
    hfi.comp (he.mono inter_subset_left) inter_subset_right, ?_⟩
  change (e.symm ∘ f) '' Metric.closedBall 0 1 = K
  rw [image_comp, hfL]
  exact e.toPartialEquiv.symm_image_image_of_subset_source hKs
theorem z9m
    {A : l5.{u}}
    (e : Qb A.carrier cZ)
    (he : Qc (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qc (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {K : Set A.carrier} (hK : Qf K) (hKs : K ⊆ e.source)
    (l7 : closure (interior K) = K)
    (c : Qb e8 A.carrier)
    (hc : Qc CylModel (𝓡 3) ∞ c c.source)
    (hci : Qc (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hcs : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hct : c.target ⊆ e.source)
    (cW : frontier K = range (fun z : aZ => c (z, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ (c.symm y).2 ≤ 0) :
    ∃ (r : ℝ) (D : ahm A),
      0 < r ∧ r < 1 / 2 ∧ D.closedBall = K ∧
      D.map '' Metric.ball 0 2 ⊆ e.source ∧
      ∀ (z : aZ) (s : ℝ), |s| < r →
        D.map ((1 + s) • z.val) = c (z, s) := by
  let n := kal
  let j := n.toHomeomorph.toOpenPartialHomeomorph.trans c
  have hjt : j.target = c.target := by simp [j]
  have hjs : univ ×ˢ Ioo (-δ) δ ⊆ j.source := by
    intro z hz
    refine ⟨mem_univ _, hcs ?_⟩
    change (z.1, -z.2) ∈ univ ×ˢ Ioo (-δ) δ
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hj0 (z : aZ) : j (z, 0) = c (z, 0) := by
    change c (z, -(0 : ℝ)) = c (z, 0)
    rw [neg_zero]
  have cLj : frontier K = range (fun z : aZ => j (z, 0)) := by
    simpa only [hj0] using cW
  have iGI (y : A.carrier) (hy : y ∈ j.target) :
      y ∈ K ↔ 0 ≤ (j.symm y).2 := by
    change y ∈ K ↔ 0 ≤ -(c.symm y).2
    simpa only [neg_nonneg] using kH y (hjt ▸ hy)
  obtain ⟨b, hbs, hbt, hb, hbi, hbK⟩ := qFI
    e he hei hK hKs l7 j
    (hc.comp n.contMDiff.contMDiffOn inter_subset_right)
    (n.symm.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left))
    hδ hjs (hjt.symm ▸ hct) cLj iGI
  have hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1 := by
    rw [b.bF5 hbs hbK, cW]
    ext y
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      exact ⟨z, by rw [hs0]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have mo (z : aZ) (s : ℝ) (hs : 0 < s) (hsδ : s < δ) :
      c (z, s) ∉ b '' Metric.closedBall 0 1 := by
    rw [hbK]
    have hzs : (z, s) ∈ c.source :=
      hcs ⟨mem_univ _, by constructor <;> linarith⟩
    intro h
    have hle := (kH _ (c.map_source hzs)).mp h
    rw [c.left_inv hzs] at hle
    exact hs.not_ge hle
  obtain ⟨r, D, hr, a9N, hD, hDt, hmatch⟩ :=
    qFG b hbs hb hbi c hc hci
      hδ hcs hzero mo
  exact ⟨r, D, hr, a9N, hD.trans hbK, hDt.trans hbt, hmatch⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem kam
    {Q : l5.{u}} {ι : Type*} {U : Set Q.carrier}
    (B : ι → ahm Q)
    (f4W : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall)
    (hUB : U = (⋃ i, (B i).closedBall)ᶜ)
    (c : ι → Qb e8 Q.carrier)
    (hc : ∀ i, Qc CylModel (𝓡 3) ∞ (c i) (c i).source)
    (hci : ∀ i, Qc (𝓡 3) CylModel ∞ (c i).symm (c i).target)
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hsource : ∀ i, univ ×ˢ Ioo (-δ i) (δ i) ⊆ (c i).source)
    (hzero : ∀ i, c i '' (univ ×ˢ ({0} : Set ℝ)) = frontier (B i).closedBall)
    (mo : ∀ i (z : aZ) (s : ℝ), 0 < s → s < δ i → c i (z, s) ∈ U) :
    ∃ D : ι → ahm Q, ∃ r : ι → ℝ,
      (∀ i, 0 < r i ∧ r i < 1 / 2) ∧
      (∀ i, (D i).closedBall = (B i).closedBall) ∧
      (∀ i j, i ≠ j → Disjoint (D i).closedBall (D j).closedBall) ∧
      U = (⋃ i, (D i).closedBall)ᶜ ∧
      ∀ i (z : aZ) (s : ℝ), |s| < r i →
        (D i).map ((1 + s) • z.val) = c i (z, s) := by
  classical
  have hzero' (i) : c i '' (univ ×ˢ ({0} : Set ℝ)) =
      (gPN (B i)) '' Metric.sphere 0 1 := by
    change c i '' (univ ×ˢ ({0} : Set ℝ)) = (B i).map '' Metric.sphere 0 1
    rw [← eZA, hzero]
  have erO (i) (z : aZ) (s : ℝ) (hs : 0 < s) (hsδ : s < δ i) :
      c i (z, s) ∉ (gPN (B i)) '' Metric.closedBall 0 1 := by
    have h := mo i z s hs hsδ
    rw [hUB] at h
    exact fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
  choose r D hr a9N hDB _ hmatch using fun i =>
    qFG (gPN (B i))
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
      (B i).agA (B i).yF (c i) (hc i) (hci i)
      (hδ i) (hsource i) (hzero' i) (erO i)
  have kan (i) : (D i).closedBall = (B i).closedBall := hDB i
  refine ⟨D, r, fun i => ⟨hr i, a9N i⟩, kan, ?_, ?_, hmatch⟩
  · intro i j hij
    rw [kan, kan]
    exact f4W i j hij
  · simpa only [kan] using hUB
end PoincareMT.M38
end
