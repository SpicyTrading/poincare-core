/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part328
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private def f3p (v : Fin 3 → Real) := min (v 0) (min (v 1) (v 2))
private theorem qrI {v : Fin 3 → Real} (h : ∀ i, 0 < v i) :
    0 < f3p v := lt_min (h 0) (lt_min (h 1) (h 2))
private theorem mrM (v : Fin 3 → Real) (i : Fin 3) : f3p v ≤ v i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
theorem zBS
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ds : Fin 3 → alJ M P p e,
      (ds 0).model = Saddle.shear ∧
      (ds 1).model = Saddle.Nested.shear (3 / 10) ∧
      (ds 2).model = Saddle.Nested.shear (3 / 10) ∧
      (ds 0).ap8 0 = Saddle.bGI ∧
      (ds 2).ap8 = bYh (ds 1).ap8 ∧
      1 < Saddle.Nested.height ((ds 1).ap8 0) ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height ((ds 1).ap8 0) = 0 ∧
      (∀ i, (ds i).D = (ds 0).D ∧ (ds i).frame = (ds 0).frame ∧
        (ds i).r = (ds 0).r ∧ (ds i).delta = (ds 0).delta ∧
        (ds i).strips = (ds 0).strips ∧ (ds i).a = (ds 0).a ∧
        (ds i).b = (ds 0).b ∧ (ds i).blB = (ds 0).blB ∧
        (ds i).blC = (ds 0).blC ∧ (ds i).ends = (ds 0).ends ∧
        (ds i).eta = (ds 0).eta ∧ (ds i).scale = (ds 0).scale) ∧
      (Nat.card (ds 0).ends.aE1 = 1 ∨
        Nat.card (ds 0).ends.aE1 = 2) ∧
      (∀ i, Nonempty (eYr (ds i))) ∧
      ∀ i,
        (∀ y, inner Real (M.v : E3) y = inner Real (M.v : E3) (g p) →
          (ds i).D y = y) ∧
        2 * (ds i).r < Real.sqrt (ds i).scale * (ds i).aPi ∧
        ∃ a ε : Real, 0 < a ∧ 0 < ε ∧ 8 * (ds i).r < a ∧
          agC a ⊆ e.source ∧
          ∃ R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
            (∀ x ∈ agC a, R x = Saddle.toE2 ((ds i).frame (g (e x)))) ∧
            ∀ x ∈ agC a, ∀ t ∈ Icc (-ε) ε,
              (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈
                (ds i).frame '' range g ↔ -x 0 ^ 2 + x 1 ^ 2 = t) ∧
              (Saddle.toE3 (R x) (inner Real (M.v : E3) (g p) + t) ∈
                (ds i).frame '' ((ds i).aa7 '' sphere (0 : E3) 1) ↔
                -x 0 ^ 2 + x 1 ^ 2 = t) := by
  have hv : ‖(M.v : E3)‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using M.v.property
  obtain ⟨s, hs, _, _, d₀, ezT, qrJ, hd₀, mrc, u₀, hu₀, hus₀, qry,
      T₀, H₀, hH₀, zDt, _, _, _, _, mrz⟩ :=
    Saddle.zDu (M.tree.bhS hg) hv p hc
      e he0 hep he hei zF zero_lt_one
  obtain ⟨d₁, eeT, zDv, zDw, hd₁, j6k, _, u₁, hu₁, hus₁,
      hus₂, afuJ, T₁, H₁, hH₁, qrK, _, _, _, mrA, zDx, _⟩ :=
    zCX (M.tree.bhS hg) hv p hc
      e he0 hep he hei zF hs
  let model : Fin 3 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    ![Saddle.shear, Saddle.Nested.shear (3 / 10), Saddle.Nested.shear (3 / 10)]
  let chart : Fin 3 → OpenPartialHomeomorph E2 S2 :=
    ![d₀, d₁, bYh d₁]
  let transport : Fin 3 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := ![T₀, T₁ 0, T₁ 1]
  let u : Fin 3 → Real := ![u₀, u₁, u₁]
  have hu (i) : 0 < u i := by fin_cases i <;> assumption
  have ayi (i) : model i = Saddle.shear ∨
      model i = Saddle.Nested.shear (3 / 10) := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hzero (i) : 0 ∈ (chart i).source := by
    fin_cases i
    · exact ezT
    · exact eeT
    · apply (j6z d₁ 0).mpr
      simpa only [map_zero] using eeT
  have lC (i) : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart i) (chart i).source := by
    fin_cases i
    · exact hd₀
    · exact hd₁
    · exact qrA d₁ hd₁
  have zDy (i) : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chart i).symm (chart i).target := by
    fin_cases i
    · exact mrc
    · exact j6k
    · exact qrB d₁ j6k
  have hsource (i) : closedBall (0 : E2) (u i) ⊆ (chart i).source := by
    fin_cases i <;> assumption
  have adD (i) : ∀ x ∈ closedBall (0 : E2) (u i), Real.sqrt s • x ∈ e.source := by
    fin_cases i <;> assumption
  have ju (i) (y : E3) : inner Real (M.v : E3) (transport i y) =
      inner Real (M.v : E3) (g p) + s * (y 2 - model i (chart i 0) 2) := by
    fin_cases i
    · change inner Real (M.v : E3) (T₀ y) = _
      rw [zDt]
      change _ = _ + s * (y 2 - Saddle.height (d₀ 0))
      rw [qrJ, Saddle.dWh]
      ring
    · exact qrK 0 y
    · change inner Real (M.v : E3) (T₁ 1 y) =
        inner Real (M.v : E3) (g p) + s *
          (y 2 - Saddle.Nested.height (bYh d₁ 0))
      simpa only [iHB] using qrK 1 y
  have hmatch (i) : ∀ x ∈ closedBall (0 : E2) (u i),
      transport i (model i (chart i x)) = g (e (Real.sqrt s • x)) := by
    fin_cases i
    · intro x hx
      change T₀ (Saddle.shear (d₀ x)) = _
      rw [← hH₀]
      exact mrz x hx
    · intro x hx
      change T₁ 0 (Saddle.Nested.shear (3 / 10) (d₁ x)) = _
      rw [← hH₁]
      exact mrA x hx
    · intro x hx
      change T₁ 1 (Saddle.Nested.shear (3 / 10) (bYh d₁ x)) = _
      rw [← hH₁]
      exact zDx x hx
  let axis : E3 := EuclideanSpace.single 2 1
  let J : E3 ≃ₗᵢ[Real] E3 := Submodule.reflection (Real ∙ ((M.v : E3) - axis))ᗮ
  have hJv : J M.v = axis := Submodule.reflection_sub (by simp [axis, hv])
  let frame := J.toContinuousLinearEquiv.toDiffeomorph
  have hframe (y : E3) : frame y 2 = inner Real (M.v : E3) y := by
    have hinner := J.inner_map_map (M.v : E3) y
    rw [hJv] at hinner
    simpa [frame, axis, PiLp.inner_apply] using hinner
  have aae (i : Fin 3) :=
    zDm hg frame hframe he0 hep he hei hc zF
      ((model i).trans (transport i)) hs (hu i) (hsource i) (adD i) (hmatch i)
  choose A ε hA hε hAS Q hQ zDz using aae
  let bound : Fin 3 → Real := fun i => min (Real.sqrt s * u i / 2) (A i / 16)
  have hbound (i) : 0 < bound i := by
    dsimp [bound]
    exact lt_min (div_pos (mul_pos (Real.sqrt_pos.mpr hs) (hu i)) (by norm_num))
      (div_pos (hA i) (by norm_num))
  obtain ⟨r, w, zDA, δ, a, b, a₀, b₀, F, K, V, D, labels, L, R,
      hr, azm, hrs, hw, zDB, hηw, cel, hab, hFs, hF, hFi, bph,
      zDC, lP, sW, hchain, agO, bOB, hpair,
      hK, dON, hV, hpV, hDV, hDK, hDh, asP, hflat,
      hδ, zDD, _, hδr, ae0, axW, b1e⟩ :=
    zzi M hg P hP adJ (interior_subset hp)
      hc e he0 hep he hei zF (qrI hbound)
  have zDE (i) : 2 * r < Real.sqrt s * u i := by
    have hh := azm.trans_le ((mrM bound i).trans (min_le_left _ _))
    linarith
  have zDF (i) : 8 * r < A i := by
    have hh := azm.trans_le ((mrM bound i).trans (min_le_right _ _))
    linarith
  obtain ⟨_, eeS, _, _, _, mri, _, _, rP⟩ :=
    M.mrj hg P hP adJ (interior_subset hp) hc
      e he0 hep he hei zF zero_lt_one
  let v : Fin 3 → Real := fun i => u i / 4
  have alA (i) : 0 < v i := by dsimp [v]; exact div_pos (hu i) (by norm_num)
  let q : Fin 3 → Fin 3 → E2 := fun i =>
    ![WithLp.toLp 2 ![v i, 0], WithLp.toLp 2 ![-v i, 0], WithLp.toLp 2 ![0, v i]]
  have hq (i j) : q i j ∈ closedBall (0 : E2) (u i) := by
    apply closedBall_subset_closedBall (show 2 * v i ≤ u i by dsimp [v]; linarith [hu i])
    apply eeB (alA i).le
    fin_cases j <;> simp [q, agC, abs_of_pos (alA i), (alA i).le]
  have aqD (i j) : inner Real (M.v : E3) (transport i (model i (chart i (q i j)))) =
      inner Real (M.v : E3) (g p) + s * (-(q i j 0)^2 + (q i j 1)^2) := by
    rw [hmatch i _ (hq i j), zF _ (adD i _ (hq i j))]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hs.le]
    ring
  let gap : Fin 3 → Real := fun i => s * v i ^ 2
  have o8 (i) : 0 < gap i := mul_pos hs (sq_pos_of_pos (alA i))
  let η := min δ (min eeS (f3p gap)) / 2
  have hη : 0 < η := by
    exact div_pos (lt_min hδ (lt_min mri (qrI o8))) (by norm_num)
  have hηδ : η < δ := by
    have := min_le_left δ (min eeS (f3p gap))
    dsimp [η] at hη ⊢
    linarith
  have hηε : η ≤ eeS := by
    have := (min_le_right δ (min eeS (f3p gap))).trans (min_le_left _ _)
    dsimp [η] at hη ⊢
    linarith
  have zDG (i) : η < gap i := by
    have := ((min_le_right δ (min eeS (f3p gap))).trans
      (min_le_right _ _)).trans (mrM gap i)
    dsimp [η] at hη ⊢
    linarith
  obtain ⟨ends, jG, j4, j6m, csR⟩ := rP η hη hηε
  have hcount : Nat.card ends.aE1 = 1 ∨ Nat.card ends.aE1 = 2 := by
    rcases csR with ⟨hone, _⟩ | ⟨_, E, _⟩
    · exact Or.inl hone
    · exact Or.inr (by simpa using (Nat.card_congr E).symm)
  have hcard : Fintype.card ends.a67 = 3 := by
    rw [← Nat.card_eq_fintype_card, ends.mrk, j6m]
  let ds : Fin 3 → alJ M P p e := fun i => {
    D := D
    frame := frame
    bjF := hframe
    ezG := J.isometry
    ezH := J.map_zero
    r := r
    delta := δ
    r_pos := hr
    dGM := hrs
    avI := hδ
    eYz := hδr
    brz := hDh
    strips := F
    a := a
    b := b
    blB := L
    blC := R
    eeL := by
      intro t ht
      obtain ⟨hAB, _, oW, ayC⟩ := b1e t ht
      exact ⟨fun j => ⟨(hAB j).1, (hAB j).2.1, (hAB j).2.2.1,
        (hAB j).2.2.2.1, (hAB j).2.2.2.2.1⟩, oW, ayC⟩
    model := model i
    aqJ := ayi i
    transport := transport i
    scale := s
    iO := hs
    ap8 := chart i
    c3Q := hzero i
    c3P := lC i
    dsb := zDy i
    aPi := u i
    cKT := hu i
    eeR := hsource i
    dsa := adD i
    bUz := ju i
    matching := hmatch i
    ends := ends
    eta := η
    aIP := hη
    dWi := hηδ
    bYi := jG
    bYj := j4
    labels := (Fintype.equivFinOfCardEq hcard).symm
    aZa := fun j => chart i (q i j)
    dGP := by
      intro j hj
      rw [jG, j4, aqD] at hj
      have dMB := zDG i
      dsimp [gap] at dMB
      fin_cases j <;> norm_num [q] at hj <;> nlinarith [hj.1, hj.2] }
  have zDH (i : Fin 3) : Nonempty (eYr (ds i)) := ⟨{
    width := w
    cUn := zDA
    j6h := f3p bound
    eYw := a₀
    eYx := b₀
    iHJ := labels
    support := K
    j6i := V
    anr := hw
    zBk := zDB
    j5Z := hηw
    zBl := cel
    zBm := azm
    iHw := zDD
    zBn := hab
    source_eq := hFs
    smooth := hF
    bru := hFi
    height := bph
    disjoint := zDC
    rE_in_core := lP
    rE_cover := sW
    qqV := hchain
    zBp := agO
    zBq := bOB
    zBr := hpair
    f3e := hK
    zBs := dON
    zBt := hV
    aCc_fixedNeighborhood := hpV
    zBv := hDV
    mra := hDK
    qqW := asP
    flattening := hflat
    qqX := ae0
    zBw := axW
    zBx := fun t ht => ⟨(b1e t ht).1, (b1e t ht).2.1⟩ }⟩
  refine ⟨ds, rfl, rfl, rfl, qrJ, rfl, zDv, zDw, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨hcount, zDH, ?_⟩
    intro i
    exact ⟨asP, zDE i, A i, ε i, hA i, hε i, zDF i, hAS i,
      Q i, hQ i, zDz i⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
