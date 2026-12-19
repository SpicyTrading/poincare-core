/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part350
import PoincareCore.Part351
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
structure c3S (d : alJ M P p e) (η : Real) where
  j6o : 0 < η
  lower : Fin 2 → S1 → S2
  upper : S1 → S2
  separator : S2 → Real
  dsc : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞
    (fun q : S2 => inner Real (M.v : E3) (d.aa7 q))
  j6p : inner Real (M.v : E3) (d.aa7 (d.ap8 0)) =
    inner Real (M.v : E3) (g p)
  a9X : ∀ i, ContMDiff (𝓡 1) (𝓡 2) ∞ (lower i)
  mrn : ∀ i, Injective (lower i)
  qrg : ∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (lower i) q)
  iHK : {q : S2 | inner Real (M.v : E3) (d.aa7 q) =
    inner Real (M.v : E3) (g p) - η} = range (lower 0) ∪ range (lower 1)
  qrh : Continuous separator
  j6q : ∀ q : S2, inner Real (M.v : E3) (d.aa7 q) ≤
    inner Real (M.v : E3) (g p) - η → separator q ≠ 0
  qri : ∀ q, separator (lower 0 q) < 0
  qrj : ∀ q, 0 < separator (lower 1 q)
  eNi : ContMDiff (𝓡 1) (𝓡 2) ∞ upper
  mrp : Injective upper
  qrk : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) upper q)
  iHL : {q : S2 | inner Real (M.v : E3) (d.aa7 q) =
    inner Real (M.v : E3) (g p) + η} = range upper
  j6r : ∀ q : S2, inner Real (M.v : E3) (d.aa7 q) =
    inner Real (M.v : E3) (g p) - η →
    mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) q ≠ 0
  j6s : ∀ q : S2, inner Real (M.v : E3) (d.aa7 q) =
    inner Real (M.v : E3) (g p) + η →
    mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) q ≠ 0
theorem zCf
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ η ∈ Ioc (0 : Real) ε,
      Nonempty (c3S d η) := by
  obtain ⟨εₗ, hεₗ, jG⟩ := zCh d zF
  obtain ⟨εᵤ, hεᵤ, j4⟩ := zCj d zF
  obtain ⟨εᵣ, hεᵣ, l7⟩ := zCk d zF
  obtain ⟨hh, hc, _⟩ := qro d zF
  refine ⟨min εₗ (min εᵤ εᵣ), lt_min hεₗ (lt_min hεᵤ hεᵣ), ?_⟩
  intro η hη
  have hηl : η ≤ εₗ := hη.2.trans (min_le_left _ _)
  have hηu : η ≤ εᵤ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr : η ≤ εᵣ := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, l, hC, hCi, hCd, hCl, hl, hlz, hln, hlp⟩ := jG η ⟨hη.1, hηl⟩
  obtain ⟨B, hB, hBi, hBd, hBl⟩ := j4 η ⟨hη.1, hηu⟩
  refine ⟨{
    j6o := hη.1
    lower := C, upper := B, separator := l
    dsc := hh, j6p := hc
    a9X := hC, mrn := hCi, qrg := hCd
    iHK := hCl, qrh := hl, j6q := hlz
    qri := hln, qrj := hlp
    eNi := hB, mrp := hBi, qrk := hBd
    iHL := hBl.symm
    j6r := ?_, j6s := ?_ }⟩
  · intro q hq
    apply l7 (-η) ⟨by linarith, by linarith [hεᵣ, hη.1]⟩ (by linarith [hη.1]) q
    simpa only [sub_eq_add_neg] using hq
  · intro q hq
    exact l7 η ⟨by linarith [hεᵣ, hη.1], hηr⟩ hη.1.ne' q hq
def c3S.f3i {d : alJ M P p e} {η : Real}
    (a : c3S d η) : Fin 3 → S1 → S2 := ![a.lower 0, a.lower 1, a.upper]
structure j6g (d : alJ M P p e) (η : Real)
    (a : c3S d η) where
  seed : Fin 3 → S2
  chart : Fin 3 → Qa E2 S2
  mq8 : ∀ i : Fin 2, inner Real (M.v : E3) (d.aa7 (seed i.castSucc)) <
    inner Real (M.v : E3) (g p) - η
  qqT : inner Real (M.v : E3) (g p) + η <
    inner Real (M.v : E3) (d.aa7 (seed 2))
  source : ∀ i, closedBall 0 1 ⊆ (chart i).source
  smooth : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart i) (chart i).source
  yF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart i).symm (chart i).target
  zCl : ∀ i, chart i '' closedBall 0 1 = closure (connectedComponentIn
    {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉
      Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η)} (seed i))
  qqU : ∀ i, chart i '' ball 0 1 = connectedComponentIn
    {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉
      Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η)} (seed i)
  boundary : ∀ i, chart i '' sphere (0 : E2) 1 = range (a.f3i i)
  disjoint : ∀ i j, i ≠ j → Disjoint (chart i '' closedBall 0 1) (chart j '' closedBall 0 1)
  cover : (⋃ i, chart i '' ball 0 1) =
    {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉
      Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η)}
theorem c3S.zzx {d : alJ M P p e} {η : Real}
    (a : c3S d η) : Nonempty (j6g d η a) := by
  let h : S2 → Real := fun q => inner Real (M.v : E3) (d.aa7 q)
  let c := inner Real (M.v : E3) (g p)
  have hab : c - η ≤ c + η := by linarith [a.j6o]
  obtain ⟨pₗ, mₗ, hmₗ, _, _, _, _, hdis, hclosed, hopen⟩ :=
    zBJ a.dsc a.j6r
      a.lower a.a9X a.mrn a.qrg a.iHK
      a.separator a.qrh a.j6q a.qri a.qrj
      ⟨d.ap8 0, by rw [a.j6p]; linarith [a.j6o]⟩
  obtain ⟨pᵤ, hpᵤ, mᵤ, hsu, hmu, zCm, hcu, hbu, fIf, zCn⟩ :=
    zCo a.dsc a.j6s
      a.eNi a.mrp a.qrk a.iHL
  have zCp : IsPreconnected (h ⁻¹' Ioi (c + η)) := by
    rw [show h ⁻¹' Ioi (c + η) = mᵤ '' ball 0 1 from hbu.symm]
    exact isPreconnected_ball.image mᵤ (mᵤ.continuousOn.mono (ball_subset_closedBall.trans hsu))
  have zCq : connectedComponentIn (h ⁻¹' Ioi (c + η)) pᵤ = h ⁻¹' Ioi (c + η) :=
    (connectedComponentIn_subset _ _).antisymm
      (zCp.subset_connectedComponentIn hpᵤ Subset.rfl)
  have hbelow (i : Fin 2) : inner Real (M.v : E3) (d.aa7 (pₗ i)) < c - η := (hmₗ i).1
  have j6t (i : Fin 2) := qq6
    a.dsc.continuous hab (hbelow i)
  have qrq := zBV
    a.dsc.continuous hab hpᵤ
  have j6u (i : Fin 2) : Disjoint (mₗ i '' closedBall 0 1) (mᵤ '' closedBall 0 1) := by
    rw [Set.disjoint_left]
    intro q hql hqu
    have zCr : q ∈ mₗ 0 '' closedBall 0 1 ∪ mₗ 1 '' closedBall 0 1 := by
      fin_cases i
      · exact Or.inl hql
      · exact Or.inr hql
    have hhq : h q ≤ c - η := hclosed.subset zCr
    have hqh : c + η ≤ h q := hcu.subset hqu
    linarith [a.j6o]
  refine ⟨{
    seed := ![pₗ 0, pₗ 1, pᵤ], chart := ![mₗ 0, mₗ 1, mᵤ]
    mq8 := ?_, qqT := hpᵤ
    source := ?_, smooth := ?_, yF := ?_
    zCl := ?_, qqU := ?_, boundary := ?_
    disjoint := ?_, cover := ?_ }⟩
  · intro i
    fin_cases i <;> exact hbelow _
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.1
    · exact (hmₗ 1).2.1
    · exact hsu
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.2.1
    · exact (hmₗ 1).2.2.1
    · exact hmu
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.2.2.1
    · exact (hmₗ 1).2.2.2.1
    · exact zCm
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.2.2.2.1.trans (congrArg closure (j6t 0).symm)
    · exact (hmₗ 1).2.2.2.2.1.trans (congrArg closure (j6t 1).symm)
    · exact zCn.trans (congrArg closure qrq.symm)
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.2.2.2.2.1.trans (j6t 0).symm
    · exact (hmₗ 1).2.2.2.2.2.1.trans (j6t 1).symm
    · exact hbu.trans (zCq.symm.trans qrq.symm)
  · intro i
    fin_cases i
    · exact (hmₗ 0).2.2.2.2.2.2
    · exact (hmₗ 1).2.2.2.2.2.2
    · exact fIf
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact hdis | exact hdis.symm |
        exact j6u 0 | exact j6u 1 | exact (j6u 0).symm | exact (j6u 1).symm
  · have hunion : (⋃ i : Fin 3, ![mₗ 0, mₗ 1, mᵤ] i '' ball 0 1) =
        (mₗ 0 '' ball 0 1) ∪ (mₗ 1 '' ball 0 1) ∪ (mᵤ '' ball 0 1) := by
      ext q
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro ((h₀ | h₁) | h₂)
        · exact ⟨0, h₀⟩
        · exact ⟨1, h₁⟩
        · exact ⟨2, h₂⟩
    rw [hunion, hopen, hbu]
    ext q
    simp only [mem_union, mem_preimage, mem_Iio, mem_ofPred_eq, mem_Icc, not_and_or, not_le]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5w
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {a b : ℝ}
    {j : (Fin 2 → ℝ) → X0}
    (P : uY e
      (R ∩ aau phi ⁻¹' AddCircle.nV p a b) j)
    (hN : IsCompact (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (hopen : IsOpen ((Subtype.val :
      ↥(R ∩ aau phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X0 → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, aau phi x = (a : C0) + (f x : C0))
    (hpos : ∀ x ∈ U,
      x ∈ interior (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U,
      x ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.2 = wM phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (R ∩ aau psi ⁻¹' {(a : C0)}) =
        ((R ∩ aau phi ⁻¹' {(a : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ aau psi ⁻¹' {(b : C0)}) =
        (R ∩ aau phi ⁻¹' {(b : C0)}) ∧
      (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
        P.vY := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := he.locallyCompactSpace
  let N := R ∩ aau phi ⁻¹' AddCircle.nV p a b
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    acr.gXW he hN ejA hA0
      hU aSt hf asx (fun x hx => hpos x (aSt hx))
      (fun x hx => hzero x (aSt hx)) hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    acr.gXX P hN he hopen isOpen_interior
      ejz cWV ho0 (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Continuous old := continuous_const.min (continuous_const.max cWV)
  have hgc : Continuous g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X0 → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : ι) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X0) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X0) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier N \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X0, ℝ) := ⟨fun x => g x - old x, hgc.sub hoc⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((hg i).add (ho i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X0) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx)
  obtain ⟨psi, hPL, hF, hF0, fO, kJ, apq, G, hG⟩ :=
    jw.rsi hd F0 w hw ara
  have hnormal (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).2 = rG phi x := by
    have h := congrArg Prod.snd (hG t x)
    exact h
  have d0r (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).1.2 = wM phi x := by
    have h := congrArg (fun z : (C0 × C0) × C0 => z.1.2) (hG t x)
    exact h
  have bvl (x : X0) (hx : x ∉ interior A) :
      aau psi x = aau phi x := by
    rw [apq, ara x hx, AddCircle.coe_zero, add_zero]
  have cEW (x : X0) (hx : x ∈ interior A) :
      aau psi x = (a : C0) + (g x : C0) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    rw [apq, zW x (aSt bjT)]
    change (a : C0) + (f x : C0) + ((g x - old x : ℝ) : C0) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have cMX (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (a : C0) + (u : C0) ≠ (b : C0) := by
    intro h
    have huI : a + u ∈ Ico (a - rm) (a - rm + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have hbI : b ∈ Ico (a - rm) (a - rm + p) := by constructor <;> linarith
    rw [← AddCircle.coe_add] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico huI hbI).mp h
    linarith [hu.2]
  refine ⟨psi, A, G.toHomotopy.toContinuousMap, hA, heA, hSA, hAU,
    G.apply_zero, G.apply_one, (fun t x hx => G.prop t x hx), hnormal,
    d0r, hPL, hF, hF0, fO, kJ, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier N ↔ x ∈ R ∩ aau phi ⁻¹' {(a : C0)} := by
        change _ ↔ x ∈ R ∧ aau phi x = (a : C0)
        rw [and_iff_right hxR, zW x hxU,
          (AddCircle.gc6 p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      change (x ∈ R ∧ aau psi x = (a : C0)) ↔ _
      rw [and_iff_right hxR, cEW x hx, (AddCircle.gc6 p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      change (x ∈ R ∧ aau psi x = (a : C0)) ↔
        ((x ∈ R ∧ aau phi x = (a : C0)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      rw [bvl x hx]
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · ext x
    change (x ∈ R ∧ aau psi x = (b : C0)) ↔
      (x ∈ R ∧ aau phi x = (b : C0))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [cEW x hx, zW x (aSt bjT)]
      simp only [cMX _ (aUM x), cMX _ (hbound x (aSt bjT)), and_false]
    · rw [bvl x hx]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      change (x ∈ R ∧ aau psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, cEW x hx,
        (AddCircle.m86 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change (x ∈ R ∧ aau psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ aau phi x ∈ AddCircle.nV p a b) ∧ x ∉ P.acw
      rw [and_iff_left bcT, bvl x hx]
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
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abY0
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ}
    {j : (Fin 2 → ℝ) → X} (P : uY e (wQ phi a b) j)
    (hN : IsCompact (wQ phi a b)) (he : j3 e (wQ phi a b))
    (hopen : IsOpen ((Subtype.val : wQ phi a b → X) ⁻¹' P.acw))
    {U : Set X} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, aT3 phi x = (b : C) - (f x : C))
    (hpos : ∀ x ∈ U, x ∈ interior (wQ phi a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U, x ∈ frontier (wQ phi a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H, H)) (A : Set X), IsCompact A ∧ j3 e A ∧
      P.wR ⊆ interior A ∧ A ⊆ U ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      v7 psi (b : C) = (v7 phi (b : C) \ P.acw) ∪ P.agy ∧
      v7 psi (a : C) = v7 phi (a : C) ∧
      wQ psi a b = P.vY ∧ psi ⁻¹' B = phi ⁻¹' B := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    gXW he hN ejA hA0 hU aSt hf asx
      (fun x hx => hpos x (aSt hx)) (fun x hx => hzero x (aSt hx))
      hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    gXX P hN he hopen isOpen_interior ejz cWV ho0
      (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Continuous old := continuous_const.min (continuous_const.max cWV)
  have hgc : Continuous g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : α) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier (wQ phi a b) \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X, ℝ) := ⟨fun x => old x - g x, hoc.sub hgc⟩
  have hw (i : α) : k7 (w ∘ (e i).symm) (e i).target :=
    ((ho i).add (hg i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx).symm
  have hwB (x : X) (hx : x ∈ frontier R) : w x = 0 := by
    apply ara
    exact fun h => disjoint_left.mp disjoint_interior_frontier
      (hUR (hAU (interior_subset h))) hx
  let psi := c5U phi w
  obtain ⟨aad, hF, hF0, fq⟩ := rns hd jw F0 w hw hwB
  have nT (x : R) (hx : (x : X) ∉ interior A) :
      aT3 psi x = aT3 phi x := by
    rw [koW, ara _ hx, AddCircle.coe_zero, add_zero]
  have hnormal (x : X) (hx : x ∈ interior A) :
      aT3 psi x = (b : C) - (g x : C) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    have hxR : x ∈ R := interior_subset (hUR (hAU (interior_subset hx)))
    rw [koW phi w ⟨x, hxR⟩, zW x (aSt bjT)]
    change (b : C) - (f x : C) + ((old x - g x : ℝ) : C) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have dvm (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (b : C) - (u : C) ≠ (a : C) := by
    intro h
    have huI : b - u ∈ Ico a (a + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have haI : a ∈ Ico a (a + p) := by constructor <;> linarith
    rw [← AddCircle.coe_sub] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico huI haI).mp h
    linarith [hu.2]
  refine ⟨psi, A, hA, heA, hSA, hAU, aad, hF, hF0, ?_, ?_, ?_, ?_, fq⟩
  · intro x hx
    change dvb (w _, phi x) = phi x
    rw [ara _ hx, koX]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier (wQ phi a b) ↔ x ∈ v7 phi (b : C) := by
        rw [bpG]
        change _ ↔ x ∈ R ∧ aT3 phi x = (b : C)
        rw [and_iff_right hxR, zW x hxU, (AddCircle.gXY p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      rw [bpG psi]
      change (x ∈ R ∧ aT3 psi x = (b : C)) ↔ _
      rw [and_iff_right hxR, hnormal x hx, (AddCircle.gXY p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      rw [bpG psi, bpG phi]
      change (x ∈ R ∧ aT3 psi x = (b : C)) ↔
        ((x ∈ R ∧ aT3 phi x = (b : C)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
      by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
  · rw [bpG, bpG]
    ext x
    change (x ∈ R ∧ aT3 psi x = (a : C)) ↔
      (x ∈ R ∧ aT3 phi x = (a : C))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [hnormal x hx, zW x (aSt bjT)]
      simp only [dvm _ (aUM x), dvm _ (hbound x (aSt bjT)), and_false]
    · by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      rw [ejh]
      change (x ∈ R ∧ aT3 psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, hnormal x hx, (AddCircle.m88 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change x ∈ wQ psi a b ↔ x ∈ wQ phi a b ∧ x ∉ P.acw
      rw [and_iff_left bcT, ejh, ejh]
      change (x ∈ R ∧ aT3 psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ aT3 phi x ∈ AddCircle.nV p a b)
      by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
end PoincareMT.aY.acr
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem z42
    {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [SimplyConnectedSpace M]
    {N : aPs (M := M)} (I : bf9 N) :
    ∃ C : f2y I, Nonempty (moG I C) := by
  obtain ⟨C⟩ := z4f I
  exact ⟨C, aakh I C⟩
end PoincareMT
end
