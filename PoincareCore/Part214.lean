/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part209
import PoincareCore.Part208
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
structure aAp (f : S2 → E3) (v : E3) (c R : Real) where
  f3q : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f
  avY : ‖v‖ = 1
  p : S2
  j6B : inner Real v (f p) = c
  D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞
  ccF : ∀ x, inner Real v (D x) = inner Real v x
  mrS : ∀ x, inner Real v x = c → D x = x
  K : Set E3
  mrT : IsCompact K
  support_subset : K ⊆ {x | |inner Real v x - c| ≤ R}
  j6C : ∀ x ∉ K, D x = x
  ezZ :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p))
  ε : Real
  ε_pos : 0 < ε
  mrU : ε < R
  T : Qa (S1 × Real) S2
  iG_source : T.source = univ ×ˢ Ioo (-ε) ε
  iG_smooth : Qb Iprod (𝓡 2) ∞ T T.source
  iG_symm_smooth : Qb (𝓡 2) Iprod ∞ T.symm T.target
  j6D : range (fun q : S1 => T (q, 0)) =
    connectedComponentIn ((fun p => inner Real v (f p)) ⁻¹' {c}) p
  γ : S1 → Hemisphere.Plane v
  iHW :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ
  cylinder : ∀ q t, t ∈ Ioo (-ε) ε →
    D (f (T (q, t))) = (c + t) • v + (γ q : E3)
  A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
    (Hemisphere.Plane v) (Hemisphere.Plane v) ∞
  dGY : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ
  qrT :
    ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
      range (fun p => D (f p)) = (fun p => D (f p)) '' range (fun q : S1 => T (q, 0))
  a : Real
  a_pos : 0 < a
  bgd : a < ε / 4
  eeV : a < R / 4
  s : Real
  s_pos : 0 < s
  ccG : s < a / 8
  ap9 : Qa E2 S2
  apw : Qa E2 S2
  cDi : closedBall 0 1 ⊆ ap9.source
  cDj : closedBall 0 1 ⊆ apw.source
  gN9 : Qb (𝓡 2) (𝓡 2) ∞ ap9 ap9.source
  gOb : Qb (𝓡 2) (𝓡 2) ∞ ap9.symm ap9.target
  gOa : Qb (𝓡 2) (𝓡 2) ∞ apw apw.source
  gOc : Qb (𝓡 2) (𝓡 2) ∞ apw.symm apw.target
  eeW : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1)
  eYC : ap9 '' sphere (0 : E2) 1 = range (fun q : S1 => T (q, -a))
  eYD : apw '' sphere (0 : E2) 1 = range (fun q : S1 => T (q, a))
  iHX : ap9 '' closedBall 0 1 ∪ T '' (univ ×ˢ Icc (-a) a) ∪
    apw '' closedBall 0 1 = univ
  f3r : T '' (univ ×ˢ Icc (-a) a) =
    (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ
  aWH : Qa E2 S2
  aWI : Qa E2 S2
  eYE : closedBall 0 1 ⊆ aWH.source
  eYF : closedBall 0 1 ⊆ aWI.source
  iHY : Qb (𝓡 2) (𝓡 2) ∞ aWH aWH.source
  iH1 : Qb (𝓡 2) (𝓡 2) ∞ aWH.symm aWH.target
  iHZ : Qb (𝓡 2) (𝓡 2) ∞ aWI aWI.source
  iH2 : Qb (𝓡 2) (𝓡 2) ∞ aWI.symm aWI.target
  ez0 : aWH '' closedBall 0 1 = (ap9 '' ball 0 1)ᶜ
  f3s : aWH '' ball 0 1 = (ap9 '' closedBall 0 1)ᶜ
  ez1 : aWI '' closedBall 0 1 = (apw '' ball 0 1)ᶜ
  f3t : aWI '' ball 0 1 = (apw '' closedBall 0 1)ᶜ
  aKt : E2 → E3
  aKs : E2 → E3
  gOd : ContDiff Real ∞ aKt
  gOe : ContDiff Real ∞ aKs
  iH3 : Injective aKt
  iH4 : Injective aKs
  j6E : ∀ x, Injective (fderiv Real aKt x)
  j6F : ∀ x, Injective (fderiv Real aKs x)
  iH5 : ∀ x, |inner Real v (aKt x) - (c - a)| < a / 2
  iH6 : ∀ x, |inner Real v (aKs x) - (c + a)| < a / 2
  frb : aKt '' closedBall (0 : E2) 1 =
    Poincare.Geometry.Euclidean.agE avY (c - a) s s_pos.ne' A ''
      ((fun p : S2 => aKu v p • (p : E3)) ''
        {p : S2 | 0 ≤ inner Real v (p : E3)})
  frc : aKs '' closedBall (0 : E2) 1 =
    Poincare.Geometry.Euclidean.agE avY (c + a) (-s)
      (neg_ne_zero.mpr s_pos.ne') A ''
      ((fun p : S2 => aKu v p • (p : E3)) ''
        {p : S2 | 0 ≤ inner Real v (p : E3)})
  ayM : S2 → E3
  ay8 : S2 → E3
  fqX : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ayM
  fqY : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ay8
  gOf : Disjoint (range ayM) (range ay8)
  dsd : ∀ x ∈ closedBall 0 1, ayM (aWH x) = aKt x
  dsf : ∀ x ∈ closedBall 0 1, ay8 (aWI x) = aKs x
  cKX : ∀ y ∈ ap9 '' closedBall 0 1, ayM y = D (f y)
  cKY : ∀ y ∈ apw '' closedBall 0 1, ay8 y = D (f y)
  ez2 : range ayM = aKt '' closedBall 0 1 ∪
    (fun p => D (f p)) '' (ap9 '' closedBall 0 1)
  ez3 : range ay8 = aKs '' closedBall 0 1 ∪
    (fun p => D (f p)) '' (apw '' closedBall 0 1)
  iHV : ∀ t ∈ Icc (-(2 * a)) (2 * a),
    ((fun x : Hemisphere.Plane v => (c + t) • v + (A x : E3)) '' closedBall 0 1) ∩
      range (fun p => D (f p)) = (fun p => D (f p)) '' range (fun q : S1 => T (q, t))
theorem zTp
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {v : E3} (hv : ‖v‖ = 1) (ju : ∀ p, inner Real v (f p) = h p)
    (c : Real) (hc : ∀ p, h p = c → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (hne : (h ⁻¹' {c}).Nonempty) {R : Real} (hR : 0 < R) :
    Nonempty (aAp f v c R) := by
  obtain ⟨p, hp, D, hDh, hDp, ⟨K, hK, hKR, hDK⟩, hDf,
    ε, hε, hεR, T, hTs, hT, hTi, hcenter, γ, hγ, a6w, A, hA, a8f,
    a, ha, haε, haR, s, hs, hsa, eM, eP, mwr, mws, heM, mwt, heP, mwu,
    j8t, mwv, mww, mwx, mwy, dM, dP, mwE, mwA, hdM, mwD, hdP, mwz,
    mwF, mwG, iJs, mwB, gM, gP, hgM, hgP, zTq, zTr, zTs, zTt,
    zTu, zTv, zTw, zTx, fM, fP, hfM, hfP, zTy, b2Q, cLb,
    zTz, zTA, zTB, zTC, aum⟩ :=
    zTD hf hh hv ju c hc hne hR
  refine ⟨{
    f3q := hf
    avY := hv
    p := p
    j6B := (ju p).trans hp
    D := D
    ccF := hDh
    mrS := hDp
    K := K
    mrT := hK
    support_subset := hKR
    j6C := hDK
    ezZ := hDf
    ε := ε
    ε_pos := hε
    mrU := hεR
    T := T
    iG_source := hTs
    iG_smooth := hT
    iG_symm_smooth := hTi
    j6D := ?_
    γ := γ
    iHW := hγ
    cylinder := a6w
    A := A
    dGY := hA
    qrT := a8f
    a := a
    a_pos := ha
    bgd := haε
    eeV := haR
    s := s
    s_pos := hs
    ccG := hsa
    ap9 := eM
    apw := eP
    cDi := mwr
    cDj := mws
    gN9 := heM
    gOb := mwt
    gOa := heP
    gOc := mwu
    eeW := j8t
    eYC := mwv
    eYD := mww
    iHX := mwx
    f3r := mwy
    aWH := dM
    aWI := dP
    eYE := mwE
    eYF := mwA
    iHY := hdM
    iH1 := mwD
    iHZ := hdP
    iH2 := mwz
    ez0 := mwF
    f3s := mwG
    ez1 := iJs
    f3t := mwB
    aKt := gM
    aKs := gP
    gOd := hgM
    gOe := hgP
    iH3 := zTq
    iH4 := zTr
    j6E := zTs
    j6F := zTt
    iH5 := zTu
    iH6 := zTv
    frb := zTw
    frc := zTx
    ayM := fM
    ay8 := fP
    fqX := hfM
    fqY := hfP
    gOf := zTy
    dsd := b2Q
    dsf := cLb
    cKX := zTz
    cKY := zTA
    ez2 := zTB
    ez3 := zTC
    iHV := aum }⟩
  simpa only [ju] using hcenter
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem gO1 : (fun p => inner Real v (S.D (f p))) =
    (fun p => inner Real v (f p)) := funext fun p => S.ccF (f p)
theorem eZe (q : S1) (t : Real) (ht : t ∈ Ioo (-S.ε) S.ε) :
    inner Real v (f (S.T (q, t))) = c + t := by
  rw [← S.ccF, S.cylinder q t ht]
  simp [inner_add_right, inner_smul_right, S.avY,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (S.γ q).property]
theorem mwL (x : E2) : inner Real v (S.aKt x) ≠ c := by
  intro heq
  have hb := (abs_lt.mp (S.iH5 x)).2
  rw [heq] at hb
  linarith [S.a_pos]
theorem mwM (x : E2) : inner Real v (S.aKs x) ≠ c := by
  intro heq
  have hb := (abs_lt.mp (S.iH6 x)).1
  rw [heq] at hb
  linarith [S.a_pos]
theorem zTE
    (hc : ∀ p, inner Real v (f p) = c →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    (∀ p, inner Real v (S.ayM p) = c →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ayM q)) p ≠ 0) ∧
    (∀ p, inner Real v (S.ay8 p) = c →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ay8 q)) p ≠ 0) := by
  have hcD : ∀ p, inner Real v (S.D (f p)) = c →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.D (f q))) p ≠ 0 := by
    rw [S.gO1]
    simpa only [S.ccF] using hc
  exact ⟨j8x (fun p => S.D (f p)) S.ayM v c
      S.ap9 S.aWH S.cDi S.ez0 S.aKt
      S.dsd S.cKX (fun x _ => S.mwL x) hcD,
    j8x (fun p => S.D (f p)) S.ay8 v c
      S.apw S.aWI S.cDj S.ez1 S.aKs
      S.dsf S.cKY (fun x _ => S.mwM x) hcD⟩
theorem zTF
    [Finite (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {c}))] :
    let bge := (fun p => inner Real v (S.ayM p)) ⁻¹' {c}
    let bBf := (fun p => inner Real v (S.ay8 p)) ⁻¹' {c}
    let L := (fun p => inner Real v (f p)) ⁻¹' {c}
    Finite (ConnectedComponents bge) ∧ Finite (ConnectedComponents bBf) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) + 1 =
        Nat.card (ConnectedComponents L) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) <
        Nat.card (ConnectedComponents L) := by
  let : Finite (ConnectedComponents ((fun p => inner Real v (S.D (f p))) ⁻¹' {c})) := by
    rw [S.gO1]
    infer_instance
  have ju (q : S1) (t : Real) (ht : t ∈ Ioo (-S.ε) S.ε) :
      inner Real v (S.D (f (S.T (q, t)))) = c + t := by
    rw [S.ccF]
    exact S.eZe q t ht
  have hp : inner Real v (S.D (f S.p)) = c := by
    rw [S.ccF]
    exact S.j6B
  have hcenter : range (fun q : S1 => S.T (q, 0)) =
      connectedComponentIn ((fun p => inner Real v (S.D (f p))) ⁻¹' {c}) S.p := by
    simpa only [S.gO1] using S.j6D
  have haε : S.a < S.ε := by linarith [S.bgd, S.ε_pos]
  have akj :=
    zS7 (fun p => S.D (f p)) S.ayM S.ay8 v
      S.a_pos haε S.T S.iG_source ju
      S.p hp hcenter S.ap9 S.apw S.aWH S.aWI S.cDi S.cDj
      S.eeW S.f3r S.ez0 S.ez1 S.aKt S.aKs
      S.dsd S.dsf S.cKX S.cKY
      (fun x _ => S.mwL x) (fun x _ => S.mwM x)
  dsimp only at akj
  rw [S.gO1] at akj
  exact akj
end aAp
end Poincare.Manifold.kG
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def ejH : C(D × ℝ, H) :=
  ⟨fun z => (z.1, a4X.symm (z.2 : AddCircle p)),
    continuous_fst.prodMk (a4X.symm.continuous.comp
      ((AddCircle.continuous_mk' p).comp continuous_snd))⟩
theorem ab0Z (x : D) (t : ℝ) :
    ejH (x, t) =
      (x, QuotientAddGroup.mk (fun _ : Fin 1 => t)) := by
  change (x, a4X.symm (t : AddCircle p)) = _
  rw [ab9g]
theorem ab9h :
    ejH '' (univ ×ˢ Icc 0 p) = univ := by
  ext z
  constructor
  · intro _
    exact mem_univ _
  · intro _
    obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (a4X z.2)
    refine ⟨(z.1, t), ⟨mem_univ _, ht.1, ht.2.le⟩, ?_⟩
    change (z.1, a4X.symm (t : AddCircle p)) = z
    rw [he, a4X.symm_apply_apply]
theorem ab9i (x y : D) {t u : ℝ}
    (ht : t ∈ Icc 0 p) (hu : u ∈ Icc 0 p) :
    ejH (x, t) = ejH (y, u) ↔
      x = y ∧ (t = u ∨ (t = 0 ∧ u = p) ∨ (t = p ∧ u = 0)) := by
  change (x, a4X.symm (t : AddCircle p)) =
    (y, a4X.symm (u : AddCircle p)) ↔ _
  rw [Prod.mk.injEq, a4X.symm.injective.eq_iff,
    AddCircle.coR ht hu]
noncomputable def i1l : Qa (D × ℝ) H :=
  (OpenPartialHomeomorph.refl D).prod
    ((AddCircle.openPartialHomeomorphCoe p 0).trans
      a4X.symm.toOpenPartialHomeomorph)
theorem ab9j :
    i1l.source = univ ×ˢ Ioo 0 p := by
  change univ ×ˢ ((AddCircle.openPartialHomeomorphCoe p 0).trans
    a4X.symm.toOpenPartialHomeomorph).source = _
  rw [OpenPartialHomeomorph.trans_source]
  change univ ×ˢ (Ioo 0 (0 + p) ∩
    (AddCircle.openPartialHomeomorphCoe p 0) ⁻¹' univ) = _
  rw [preimage_univ, inter_univ, zero_add]
theorem rtq (z : D × ℝ) :
    i1l z = ejH z := rfl
theorem ab9k :
    c8 (V2 × ℝ) (D ×ˢ Icc 0 p)
      ((sphere (0 : V2) 1 ×ˢ Icc 0 p) ∪ (D ×ˢ {(0 : ℝ), p})) :=
  arl.prod (aa2 (by norm_num))
def aFE (z : V2 × ℝ) :
    lY (Fin 2) (Fin 1) L :=
  (z.1, QuotientAddGroup.mk (fun _ : Fin 1 => z.2))
theorem aex.ab9l
    {β : Type*}
    {d : β → Qa
      (lY (Fin 2) (Fin 1) L) (Fin 3 → ℝ)}
    (hd : aex (Fin 2) (Fin 1) L d) :
    e5 d aFE (D ×ˢ Icc 0 p) := by
  obtain ⟨_, C, _, _, _, e, he, _⟩ := ab9k
  obtain ⟨f, ⟨K, hK, hKD, _⟩, _⟩ := he
  let a : (V2 × ℝ) →ᴬ[ℝ] ((Fin 2 ⊕ Fin 1) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 1)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
        ((ContinuousLinearMap.fst ℝ V2 ℝ).prod
          (ContinuousLinearMap.pi fun _ : Fin 1 =>
            ContinuousLinearMap.snd ℝ V2 ℝ)).toContinuousAffineMap
  have ha : fF a (D ×ˢ Icc 0 p) :=
    ⟨K, hK, hKD, K.wY a⟩
  exact hd.cxg ha
end PoincareMT.aY
end
