/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PoincareCore.Part471
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold ENNReal
namespace PoincareMT
theorem uFp
    (G : RiemannianMetric 2 d6) {U : Set d6}
    (hU : IsOpen U) (hcompact : IsCompact (closure U))
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn gamma (Icc 0 T)) (lU : MapsTo gamma (Ioo 0 T) U)
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ tau : ℝ → d6, ContinuousOn tau (Icc 0 1) →
        tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) (closure U) →
          ENNReal.ofReal (t - s) ≤ a7Q G tau 0 1) :
    ∃ eta : ℝ → d6,
      ContDiff ℝ ∞ eta ∧ EqOn eta gamma (Icc 0 T) ∧
      G.og eta (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, G.inner (eta t) (deriv eta t) (deriv eta t) = 1) ∧
      (∀ t ∈ Icc 0 T, deriv eta t ≠ 0) ∧
      HasDerivWithinAt gamma (deriv eta 0) (Ioi 0) 0 ∧
      HasDerivWithinAt gamma (deriv eta T) (Iio T) T := by
  obtain ⟨ow, _⟩ :=
    uI8
      G hU hcompact lU hlip hmin
  obtain ⟨eta, jh, heq, bPc, hd0, hdT⟩ :=
    oEy G hcompact hT hc ow
      (fun t ht => subset_closure (lU ht))
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have oHu := Ioo_subset_Icc_self hm
  have hUi : U ⊆ interior (closure U) := by
    calc
      U = interior U := hU.interior_eq.symm
      _ ⊆ interior (closure U) := interior_mono subset_closure
  have hmid : G.cV (eta (T / 2)) (deriv eta (T / 2)) = 1 := by
    have iJ : eta =ᶠ[𝓝 (T / 2)] gamma := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with t ht
      exact heq (Ioo_subset_Icc_self ht)
    rw [heq oHu, iJ.deriv_eq]
    exact oE8
      G hcompact hlip hmin hm (hUi (lU hm))
  have oM (t : ℝ) (ht : t ∈ Icc 0 T) :
      G.cV (eta t) (deriv eta t) = 1 := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt (fun x => G.cV (eta x) (deriv eta x)) 0 (Icc 0 T) s := by
      have hh := bPc.b8X hs
      change HasDerivAt
        (fun x => G.cV (eta x) (jV (n := 2) eta x)) 0 s at hh
      simp_rw [a4e] at hh
      exact hh.hasDerivWithinAt
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (show ∀ s ∈ Icc 0 T, ‖(0 : ℝ)‖ ≤ 0 from fun _ _ => by simp)
      (convex_Icc 0 T) oHu ht
    have ayt : G.cV (eta t) (deriv eta t) =
        G.cV (eta (T / 2)) (deriv eta (T / 2)) := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
    exact ayt.trans hmid
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) : deriv eta t ≠ 0 := by
    intro hz
    have hu := oM t ht
    simp only [hz, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hu
    exact zero_ne_one hu
  refine ⟨eta, jh, heq, bPc, ?_, hreg, hd0, hdT⟩
  intro t ht
  have hsq : G.cV (eta t) (deriv eta t) ^ 2 =
      G.inner (eta t) (deriv eta t) (deriv eta t) :=
    Real.sq_sqrt (G.pos (eta t) (deriv eta t) (hreg t ht)).le
  rw [oM t ht, one_pow] at hsq
  exact hsq.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 2400000 in
theorem vmD :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∀ (W : baH H)
          (G : asG
            (fun k => H.apK W.iG W.radius (W.ac2 k))
            (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ D₀ : aO G.adP,
            ∃ j : ℕ, ∃ L : d9 G.adP,
              L.epsilon = 3 * epsilon / 2 ∧ L.center = G.base ∧
              L.scale = (4 * max C 2)⁻¹ ∧ L.connection = D₀ ∧
              L.carrier ⊆ G.exhaustion j ∧ L.IsSeparating ∧
              ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
              ∃ cbb bW8 : Set G.f9.carrier,
                IsOpen cbb ∧ IsOpen bW8 ∧ IsConnected cbb ∧ IsConnected bW8 ∧
                Disjoint cbb bW8 ∧ cbb ∪ bW8 = L.lKᶜ ∧
                frontier cbb = L.lK ∧ frontier bW8 = L.lK ∧
                closure cbb = cbb ∪ L.lK ∧
                closure bW8 = bW8 ∪ L.lK ∧
                (∀ x ∈ cbb, D₀.aF x ≤ 32 * (max C 2) ^ 2) ∧
                ∃ f : ℕ → aZ → ℝ,
                  (∀ k, j ≤ sigma k ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k) ∧
                    (∀ q, |f k q| < epsilon⁻¹ / 32) ∧
                    (H.aD8 W.iG W.radius W.radius_pos
                      W.ac2 G (sigma k)) '' L.lK =
                        range (fun q : aZ =>
                          ((W.iG (W.ac2
                            (G.subsequence (sigma k)))).list.node 0).2.cO (q, f k q))) ∧
                  (∀ x ∈ cbb, ∀ᶠ k in atTop,
                    H.aD8 W.iG W.radius W.radius_pos
                      W.ac2 G (sigma k) x ∈
                        ((W.iG (W.ac2
                          (G.subsequence (sigma k)))).list.node 0).2.avK (f k)) ∧
                  (∀ x ∈ bW8, ∀ᶠ k in atTop,
                    H.aD8 W.iG W.radius W.radius_pos
                      W.ac2 G (sigma k) x ∉
                        ((W.iG (W.ac2
                          (G.subsequence (sigma k)))).list.node 0).2.avK (f k)) := by
  obtain ⟨avU, aAO, cAS, aaW⟩ :=
    vmC.{u}
  obtain ⟨aLY, aja, _, hscalar⟩ := vll.{u}
  refine ⟨min avU aLY, lt_min aAO aja,
    (min_le_left _ _).trans cAS, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  let : ConnectedSpace G.f9.carrier :=
    connectedSpace_iff_univ.mpr G.f9.connected
  intro D₀
  obtain ⟨j, L, oQ, hcenter, jg, aeS, agz, hsep, htail⟩ :=
    aaW H (hepsilon.trans (min_le_left _ _)) W G D₀
  obtain ⟨sigma, oO, a, b, if4, f, hf⟩ :=
    H.vlm W G L j agz htail
  let cbb := connectedComponentIn L.lKᶜ a
  let bW8 := connectedComponentIn L.lKᶜ b
  have bdH (k : ℕ) : Continuous (f k) ∧ (∀ q, |f k q| < epsilon⁻¹ / 32) ∧
      (H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k)) '' L.lK =
          range (fun q : aZ =>
            ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
              (q, f k q)) :=
    ⟨(hf k).2.1.continuous, (hf k).2.2.1, (hf k).2.2.2.1⟩
  have aec (x : G.f9.carrier) (hx : x ∈ cbb) : ∀ᶠ k in atTop,
      H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k) x ∈
          ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
            (f k) := by
    filter_upwards [H.oUj W G L j agz
      oO f bdH hx] with k hk
    exact hk.mp (hf k).2.2.2.2.1
  have aeB (x : G.f9.carrier) (hx : x ∈ bW8) : ∀ᶠ k in atTop,
      H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k) x ∉
          ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
            (f k) := by
    filter_upwards [H.oUj W G L j agz
      oO f bdH hx] with k hk
    exact fun hxF => (hf k).2.2.2.2.2 (hk.mpr hxF)
  have apj : IsOpen cbb ∧ IsOpen bW8 ∧ IsConnected cbb ∧
      IsConnected bW8 ∧ Disjoint cbb bW8 ∧ cbb ∪ bW8 = L.lKᶜ ∧
      frontier cbb = L.lK ∧ frontier bW8 = L.lK ∧
      closure cbb = cbb ∪ L.lK ∧
      closure bW8 = bW8 ∪ L.lK := by
    rcases if4 with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · obtain ⟨aEU, bkR, dRA, ePP, hdisj, hcover, hf₀, hf₁, hc₀, hc₁, _, _⟩ :=
        L.jDp hsep ha hb
      exact ⟨aEU, bkR, dRA, ePP, hdisj, hcover, hf₀, hf₁, hc₀, hc₁⟩
    · obtain ⟨bkR, aEU, ePP, dRA, hdisj, hcover, hf₁, hf₀, hc₁, hc₀, _, _⟩ :=
        L.jDp hsep hb ha
      exact ⟨aEU, bkR, dRA, ePP, hdisj.symm,
        (union_comm _ _).trans hcover, hf₀, hf₁, hc₀, hc₁⟩
  obtain ⟨aEU, bkR, dRA, ePP, hdisj, hcover, hf₀, hf₁, hc₀, hc₁⟩ := apj
  refine ⟨j, L, oQ, hcenter, jg, aeS, agz, hsep, sigma, oO,
    cbb, bW8, aEU, bkR, dRA, ePP, hdisj, hcover, hf₀, hf₁, hc₀, hc₁,
    ?_, f, ?_, aec, aeB⟩
  · intro x hx
    apply hscalar H (hepsilon.trans (min_le_right _ _)) W G D₀ sigma oO x
    exact (aec x hx).mono fun _ hk => hk.1
  · intro k
    exact ⟨(hf k).1, (hf k).2.1, (hf k).2.2.1, (hf k).2.2.2.1⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
theorem xdJ {s : ℝ} (hs : 0 < s) :
    deriv (fun u => avv g nY hcomplete u ^ 2) s =
      2 * dUp g nY hcomplete s *
        avv g nY hcomplete s ^ 2 := by
  have hf := (cbY g nY hcomplete).differentiable
    (by simp) s
  rw [(hf.hasDerivAt.fun_pow 2).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, dUp]
  field_simp [(cTg g nY hcomplete hs).ne']
theorem w94
    (g : ℕ → RiemannianMetric 3 cZ)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (g k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (g k).inner x u v)
    (hcomplete : ∀ k, mC (g k)) (b : ℕ → ℝ)
    (hb : ∀ᶠ k in atTop, 0 < b k)
    (hvalue : Tendsto (fun k =>
      avv (g k) (nY k) (hcomplete k) (b k) ^ 2) atTop (𝓝 2))
    (hshape : ∀ m : ℕ, Tendsto (fun k => iteratedDeriv m
      (dUp (g k) (nY k) (hcomplete k)) (b k)) atTop (𝓝 0)) :
    ∀ m : ℕ, Tendsto (fun k => iteratedDeriv m
      (fun s => avv (g k) (nY k) (hcomplete k) s ^ 2) (b k))
        atTop (𝓝 (if m = 0 then 2 else 0)) := by
  let A k s := avv (g k) (nY k) (hcomplete k) s ^ 2
  let S k := dUp (g k) (nY k) (hcomplete k)
  have hA k : ContDiff ℝ ∞ (A k) :=
    (cbY (g k) (nY k) (hcomplete k)).pow 2
  intro m
  induction m using Nat.strong_induction_on with
  | h m hm =>
    cases m with
    | zero => simpa only [iteratedDeriv_zero, if_true] using hvalue
    | succ n =>
      have hterm (j : ℕ) (_hj : j ∈ Finset.range (n + 1)) :
          Tendsto (fun k => (n.choose j : ℝ) * iteratedDeriv j (S k) (b k) *
            iteratedDeriv (n - j) (A k) (b k)) atTop (𝓝 0) := by
        have hh := ((hshape j).const_mul (n.choose j : ℝ)).mul
          (hm (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j)))
        simpa only [mul_zero, zero_mul] using hh
      have hsum : Tendsto (fun k => 2 * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j (S k) (b k) *
            iteratedDeriv (n - j) (A k) (b k)) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero, mul_zero] using
          (tendsto_finsetSum (Finset.range (n + 1)) hterm).const_mul 2
      have heq : ∀ᶠ k in atTop, iteratedDeriv (n + 1) (A k) (b k) =
          2 * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            iteratedDeriv j (S k) (b k) * iteratedDeriv (n - j) (A k) (b k) := by
        filter_upwards [hb] with k hk
        have hlocal : deriv (A k) =ᶠ[𝓝 (b k)] (fun s => 2 * (S k s * A k s)) := by
          filter_upwards [eventually_gt_nhds hk] with s hs
          have h := xdJ (g k) (nY k) (hcomplete k) hs
          simpa only [A, S, mul_assoc] using h
        rw [iteratedDeriv_succ', hlocal.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
        have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (n : ℕ∞))
        rw [iteratedDeriv_fun_mul
          ((pAT (g k) (nY k) (hcomplete k) hk).of_le hn)
          ((hA k).contDiffAt.of_le hn)]
      simpa only [Nat.succ_ne_zero, if_false] using
        hsum.congr' (heq.mono fun _ h => h.symm)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
noncomputable section
local notation "V" => cZ
local instance afc3 : NormedAddCommGroup (V →L[ℝ] ℝ) :=
  inferInstance
local instance afc4 : NormedSpace ℝ (V →L[ℝ] ℝ) :=
  inferInstance
theorem w8Y
    (g : ℕ → RiemannianMetric 3 V)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V,
        (g k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (g k).inner x u v)
    (hcomplete : ∀ k, mC (g k)) (f : ℕ → V → V) (p : ℕ → V)
    (hdomain : ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 (p k),
      ContDiffAt ℝ ∞ (f k) y ∧ (fderiv ℝ (f k) y).IsInvertible ∧ f k y ≠ 0)
    (aaL : ∀ r : ℕ, akd r
      (fun k => pullback ℝ (f k) (azz (g k))) p)
    (hshape : ∀ r : ℕ, Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => aCS (g k) ‖f k y‖ / arC (g k) ‖f k y‖)
        (p k)) atTop (𝓝 0)) :
    ∀ m r : ℕ, Tendsto (fun k => iteratedFDeriv ℝ r
      (fmx (g k) (nY k) (hcomplete k) (f k) m)
        (p k)) atTop (𝓝 0) := by
  let S k m := fmx (g k) (nY k) (hcomplete k) (f k) m
  let Z k := pullback ℝ (f k) (azz (g k))
  have hS (m : ℕ) : ∀ᶠ k in atTop, ContDiffAt ℝ ∞ (S k m) (p k) := by
    filter_upwards [hdomain] with k hk
    exact w8Z (g k) (nY k) (hcomplete k)
      hk.self_of_nhds.1 hk.self_of_nhds.2.2 m
  have hZ : ∀ᶠ k in atTop, ContDiffAt ℝ ∞ (Z k) (p k) := by
    filter_upwards [hdomain] with k hk
    exact gGI (g k) hk.self_of_nhds.1
      hk.self_of_nhds.2.1 hk.self_of_nhds.2.2
  intro m
  induction m with
  | zero =>
    intro r
    apply (hshape r).congr'
    filter_upwards [hdomain] with k hk
    have heq : S k 0 =ᶠ[𝓝 (p k)]
        (fun y => aCS (g k) ‖f k y‖ / arC (g k) ‖f k y‖) := by
      filter_upwards [hk] with y hy
      exact w80 (g k) (nY k) (hcomplete k) hy.2.2
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  | succ m hm =>
    intro r
    have hderiv (j : ℕ) : Tendsto
        (fun k => iteratedFDeriv ℝ j (fderiv ℝ (S k m)) (p k)) atTop (𝓝 0) := by
      let C := continuousMultilinearCurryRightEquiv' ℝ j V ℝ
      have hc (a : V → ℝ) (y : V) :
          iteratedFDeriv ℝ j (fderiv ℝ a) y = C (iteratedFDeriv ℝ (j + 1) a y) := by
        rw [iteratedFDeriv_succ_eq_comp_right]
        exact (C.apply_symm_apply _).symm
      simp_rw [hc]
      have h := (C.continuous.tendsto (0 : V [×(j + 1)]→L[ℝ] ℝ)).comp (hm (j + 1))
      simpa only [Function.comp_def, S, map_zero] using h
    have hz := it7
      (ContinuousLinearMap.apply ℝ ℝ : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ).flip
      (fun j _ => hderiv j) (aaL r)
      ((hS m).mono fun _ h => h.fderiv_right (m := ∞) (by simp)) hZ
    apply hz.congr'
    filter_upwards [hdomain] with k hk
    have heq : S k (m + 1) =ᶠ[𝓝 (p k)]
        (fun y => fderiv ℝ (S k m) y (Z k y)) := by
      filter_upwards [hk] with y hy
      exact w81 (g k) (nY k) (hcomplete k)
        (hy.1.differentiableAt (by simp)) hy.2.1 hy.2.2 m
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
end
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
variable (P : aov) (g : RiemannianMetric 3 cZ)
  (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (hsec : D.ahW)
include P nY hcomplete
theorem pAo (y : cZ) {b R : ℝ}
    (hb : 0 ≤ b) (aby : acJ g ‖y‖ + b < R) :
    closure (g.ball y b) ⊆ g.ball 0 R := by
  have hy : 0 ≤ acJ g ‖y‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg y)
  have afe : Continuous (fun z : cZ => g.edist y z) :=
    (@continuous_edist cZ g.toEMetricSpace.toPseudoEMetricSpace).comp
      (continuous_const.prodMk continuous_id)
  have hclosed : closure (g.ball y b) ⊆ {z | g.edist y z ≤ ENNReal.ofReal b} :=
    closure_minimal (by
      intro z hz
      change g.edist y z < ENNReal.ofReal b at hz
      exact hz.le) (isClosed_le afe continuous_const)
  intro z hz
  change g.edist 0 z < ENNReal.ofReal R
  calc
    g.edist 0 z ≤ g.edist 0 y + g.edist y z :=
      @edist_triangle cZ g.toEMetricSpace.toPseudoEMetricSpace 0 y z
    _ ≤ g.edist 0 y + ENNReal.ofReal b := add_le_add_right (hclosed hz) _
    _ = ENNReal.ofReal (acJ g ‖y‖ + b) := by
      rw [dql g nY hcomplete P,
        ENNReal.ofReal_add hy hb]
    _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hy hb)).mpr
      aby
include D hsec in
theorem xcE {a length : ℝ} (ha : 0 < a) (uj : 0 < length)
    (acH : 6 * avv g nY hcomplete a < a)
    (oT : avv g nY hcomplete a < 2 * length)
    (hR : Continuous D.aF) (y : cZ)
    (hy : acJ g ‖y‖ < a - length) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 3 * avv g nY hcomplete a ∧
      aem g D (g.ball y r) = r⁻¹ ^ 2 ∧
      closure (g.ball y r) ⊆ g.ball 0 (a + length) ∧
      IsCompact (closure (g.ball y r)) := by
  let f := avv g nY hcomplete a
  have hf : 0 < f := cTg g nY hcomplete ha
  have hsy : 0 ≤ acJ g ‖y‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg y)
  have daZ : ∃ b : ℝ, 0 < b ∧ b ≤ 3 * f ∧
      acJ g ‖y‖ + b < a + length ∧
      ∃ z ∈ g.ball y b, 1 ≤ b ^ 2 * D.aF z := by
    by_cases o9 : 2 * f ≤ acJ g ‖y‖
    · have hscalar := lTu P g D nY hcomplete hsec ha y
        o9 (by linarith only [hy, uj])
      refine ⟨f, hf, by linarith only [hf], by linarith only [hy, oT], y, ?_, hscalar⟩
      change g.edist y y < ENNReal.ofReal f
      have hself : g.edist y y = 0 :=
        @edist_self cZ g.toEMetricSpace.toPseudoEMetricSpace y
      rw [hself]
      exact ENNReal.ofReal_pos.mpr hf
    · have hsy' : acJ g ‖y‖ < 2 * f := lt_of_not_ge o9
      obtain ⟨z, hz, hzy⟩ := pz7 g nY hcomplete P y
        (by positivity : 0 < 2 * f)
      have iuo := lTu P g D nY hcomplete hsec ha z
        (by rw [hz]) (by rw [hz]; linarith only [acH, hf])
      have aYy : z ∈ g.ball y (3 * f) := by
        apply hzy.trans_lt
        rw [abs_of_pos (sub_pos.mpr hsy')]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * f)).mpr
          (by linarith only [hsy, hf])
      refine ⟨3 * f, by positivity, le_rfl, by linarith only [hsy', acH, hf, uj],
        z, aYy, ?_⟩
      have abK := mul_le_mul_of_nonneg_left iuo (by norm_num : (0 : ℝ) ≤ 9)
      nlinarith only [abK]
  obtain ⟨b, hb, hbf, aby, z, hz, mD⟩ := daZ
  have hcompact := Proofs.M09.bri g hcomplete y b
  have hbounded : BddAbove (range fun w : g.ball y b => D.aF w.1) := by
    rw [← image_eq_range]
    exact (hcompact.bddAbove_image hR.continuousOn).mono (image_mono subset_closure)
  have hsup : D.aF z ≤ aem g D (g.ball y b) :=
    le_csSup hbounded ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨r, hr, hrb, jg, iun⟩ := lSI g D hcomplete
    hR y hb (mD.trans (mul_le_mul_of_nonneg_left hsup (sq_nonneg b)))
  refine ⟨r, hr, hrb.trans hbf, jg, ?_, iun⟩
  exact (closure_mono (fun w hw => hw.trans_le (ENNReal.ofReal_le_ofReal hrb))).trans
    (pAo P g nY hcomplete y hb.le aby)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
theorem w8L (P : aov)
    (D : aO g) (q : aZ) (x : cZ) :
    D.aF (a9i g nY hcomplete
      (acJ g ‖x‖ • q.val)) = D.aF x := by
  rw [(eUu P D nY _).1,
    w8M, ← (eUu P D nY x).1]
noncomputable def pzT
    (atlas : a4w) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (q : aZ) (a b epsilon : ℝ)
    (hb : 0 < b) (he : 0 < epsilon) (aSk : epsilon < 1 / 2)
    (hunit : Q * b ^ 2 = 1) (hinner : 0 < a - b * epsilon⁻¹)
    (hscalar : D.aF (a9i g nY hcomplete
      (a • q.val)) = Q)
    (lZ : acF epsilon 0 (bDn
      (fun u => Q * avv g nY hcomplete (a + b * u) ^ 2) 1)) :
    ev2 atlas g D epsilon := by
  let N := fmw g nY hcomplete q a b epsilon⁻¹ hb
    (inv_pos.mpr he) hinner
  refine {
    epsilon_pos := he
    aiJ := aSk
    center := a9i g nY hcomplete (a • q.val)
    ahx := by rw [hscalar]; exact hQ
    patch := N
    close := ?_
  }
  change acF epsilon 0 (fun z v w =>
    D.aF (a9i g nY hcomplete (a • q.val)) *
      oP g N.coordinate z v w)
  rw [hscalar]
  let B := bDn
    (fun u => Q * avv g nY hcomplete (a + b * u) ^ 2) 1
  have heq : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = Q * oP g N.coordinate z v w := by
    intro z hz v w
    have h := w8N g nY hcomplete q a b epsilon⁻¹ hb
      (inv_pos.mpr he) hinner z hz v w
    have z8 : bDn
        (fun u => avv g nY hcomplete (a + b * u) ^ 2) b z v w =
          oP g N.coordinate z v w := by
      rw [lSJ]
      convert! h.symm using 1
    rw [← z8]
    change bDn _ 1 z v w = Q * bDn _ b z v w
    rw [lSJ, lSJ]
    have bHE := congrArg (fun r : ℝ => r * v.2 * w.2) hunit
    nlinarith only [bHE]
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := lZ
  refine ⟨lR1 heq hsmooth, bound, hbound, ?_⟩
  intro z hz
  rw [← lR0 heq 0 _ z hz]
  exact nQ z hz
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable section
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local instance afdj : NormedAddCommGroup (V →L[ℝ] ℝ) :=
  inferInstance
local instance afdk : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afdl : NormedAddCommGroup B := inferInstance
local instance afdm : NormedSpace ℝ B := inferInstance
theorem pzL
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : V → L.limit.rS.carrier)
      (_hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
      (_hi : ∀ z, (mfderiv (𝓡 3) (𝓡 3) coordinate z).IsInvertible)
      (g : RiemannianMetric 3 V)
      (_hg : g.jd = (L.limit.flow.metric 0).c7 coordinate)
      (K : Set V) (_hK : IsCompact K) (m : ℕ) (projection : V × ℝ →L[ℝ] W),
      ∃ C : ℝ, ∀ᶠ k in atTop,
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
        let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
        let f : V → cZ := fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
        ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun y => projection
          (pullback ℝ f (azz G) y,
            aCS G ‖f y‖ / arC G ‖f y‖)) z‖ ≤ C := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate hc hi g hg K hK m projection
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ k : 0 < Q k := (afJ P E t x ht hR).aez (L.subsequence k)
  let G (k : ℕ) : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  let DG (k : ℕ) : aO (G k) :=
    M13.aol (E.flow.connection (t (L.subsequence k))) (Q k) (hQ k)
  let f (k : ℕ) (z : V) := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
  let Z k y := projection (pullback ℝ (f k) (azz (G k)) y,
    aCS (G k) ‖f k y‖ / arC (G k) ‖f k y‖)
  change ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (Z k) z‖ ≤ C
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (it5 P E t x ht hR hd L coordinate hc hi K hK)
  by_contra hbad
  simp only [eventually_atTop, not_exists, not_forall, not_le] at hbad
  have hchoose (n : ℕ) : ∃ k, max N n ≤ k ∧
      ∃ z ∈ K, (n : ℝ) < ‖iteratedFDeriv ℝ m (Z k) z‖ := by
    obtain ⟨k, hk, z, hz, hn⟩ := hbad n (max N n)
    exact ⟨k, hk, z, hz, hn⟩
  choose sigma oO xaV gp9 abo using hchoose
  have xaW : Tendsto sigma atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right N n).trans (oO n)) tendsto_id
  obtain ⟨p, _hpK, tau, kB, dlV⟩ := hK.tendsto_subseq gp9
  let idx k := sigma (tau k)
  let adQ k := xaV (tau k)
  have hidx : Tendsto idx atTop atTop := xaW.comp kB.tendsto_atTop
  have cfy : Tendsto adQ atTop (𝓝 p) := dlV
  have hdomain (k : ℕ) := hN (idx k)
    ((le_max_left N (tau k)).trans (oO (tau k))) (adQ k) (gp9 (tau k))
  have hreal (k : ℕ) : ∃ gd : Σ g' : RiemannianMetric 3 V, aO g',
      (gd.1.jd =ᶠ[𝓝 (adQ k)] (G (idx k)).c7 (f (idx k))) := by
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (hdomain k).1
    obtain ⟨gk, Dk, hcoeff, _⟩ := gGJ
      (G (idx k)) (DG (idx k)) (f (idx k)) hU hpU
      (fun y hy => (hUsub hy).1) (fun y hy => (hUsub hy).2.1)
    exact ⟨⟨gk, Dk⟩, hcoeff⟩
  choose gd hgd using hreal
  have qO (r : ℕ) : Tendsto
      (fun k => iteratedFDeriv ℝ r (gd k).1.jd (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
    apply pAk P E t x ht hR L
      coordinate hc adQ p cfy idx hidx (fun k => (gd k).1) g ?_ ?_ r
    · exact Eventually.of_forall hgd
    · exact Eventually.of_forall fun y => congrFun hg y
  have d7 : Tendsto (fun k => (gd k).1.jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V B).continuous.tendsto _).comp (qO 0)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  obtain ⟨a, ha, nW⟩ := bVW
    («B» := fun _ : V => g.jd p) (K := {0}) isCompact_singleton
    continuousOn_const (fun _ _ w hw => g.pos p w hw)
  have hell : ∀ᶠ k in atTop, ∀ w : V,
      (a / 2) * ‖w‖ ^ 2 ≤ (gd k).1.inner (adQ k) w w := by
    filter_upwards [Metric.tendsto_nhds.mp d7 (a / 2) (half_pos ha)] with k hk w
    have he := (g.jd p - (gd k).1.jd (adQ k)).le_opNorm₂ w w
    change ‖g.inner p w w - (gd k).1.inner (adQ k) w w‖ ≤
      ‖g.jd p - (gd k).1.jd (adQ k)‖ * ‖w‖ * ‖w‖ at he
    have hnorm : ‖g.jd p - (gd k).1.jd (adQ k)‖ ≤ a / 2 := by
      rw [norm_sub_rev]
      simpa only [dist_eq_norm] using hk.le
    have hdiff : g.inner p w w - (gd k).1.inner (adQ k) w w ≤ (a / 2) * ‖w‖ ^ 2 := by
      calc
        _ ≤ |g.inner p w w - (gd k).1.inner (adQ k) w w| := le_abs_self _
        _ ≤ ‖g.jd p - (gd k).1.jd (adQ k)‖ * ‖w‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using he
        _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖w‖)
    have h := nW 0 (mem_singleton _) w
    change a * ‖w‖ ^ 2 ≤ g.inner p w w at h
    nlinarith only [h, hdiff]
  obtain ⟨M, hM⟩ := eventually_atTop.mp hell
  let mu (k : ℕ) := k + M
  have hmu : StrictMono mu := fun i j hij => Nat.add_lt_add_right hij M
  have nY (k : ℕ) : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V, (G (idx (mu k))).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G (idx (mu k))).inner x u v :=
    b6S
      (E.apb (t (L.subsequence (idx (mu k)))) (ht _)) _ _
  have hfg (k : ℕ) : ∀ᶠ y in 𝓝 (adQ (mu k)),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f (idx (mu k))) y :=
    (hdomain (mu k)).1.mono fun _ hy => hy.1
  have hig (k : ℕ) : ∀ᶠ y in 𝓝 (adQ (mu k)),
      (mfderiv (𝓡 3) (𝓡 3) (f (idx (mu k))) y).IsInvertible :=
    (hdomain (mu k)).1.mono fun _ hy => hy.2.1
  have hmg (k : ℕ) : ∀ᶠ y in 𝓝 (adQ (mu k)), ∀ u v : V,
      (gd (mu k)).1.inner y u v = (G (idx (mu k))).inner (f (idx (mu k)) y)
        (mfderiv (𝓡 3) (𝓡 3) (f (idx (mu k))) y u)
        (mfderiv (𝓡 3) (𝓡 3) (f (idx (mu k))) y v) := by
    filter_upwards [hgd (mu k)] with y hy u v
    exact congrArg (fun b : B => b u v) hy
  have hzero (k : ℕ) : f (idx (mu k)) (adQ (mu k)) ≠ 0 :=
    (hdomain (mu k)).1.self_of_nhds.2.2
  have hj := xal (fun k => (gd (mu k)).2)
    (fun k => DG (idx (mu k))) g.a6k
    (fun k => f (idx (mu k))) (fun k => adQ (mu k)) p m nY hfg hig hmg hzero
    (half_pos ha) (fun k => hM (mu k) (Nat.le_add_left M k))
    ⟨1, fun k => (hdomain (mu k)).2⟩
    (fun r _ => (qO r).comp hmu.tendsto_atTop)
  have hs (k : ℕ) : ContDiffAt ℝ ∞
      (fun y => (pullback ℝ (f (idx (mu k))) (azz (G (idx (mu k)))) y,
        aCS (G (idx (mu k))) ‖f (idx (mu k)) y‖ /
          arC (G (idx (mu k))) ‖f (idx (mu k)) y‖)) (adQ (mu k)) := by
    have hf := contMDiffAt_iff_contDiffAt.mp (hfg k).self_of_nhds
    have hi' : (fderiv ℝ (f (idx (mu k))) (adQ (mu k))).IsInvertible := by
      simpa only [mfderiv_eq_fderiv] using (hig k).self_of_nhds
    exact (gGI _ hf hi' (hzero k)).prodMk
      ((lSD _ (hzero k)).comp _ hf)
  have hZ := hj.clm hs projection
  obtain ⟨C, hC⟩ := hZ m (Nat.le_succ m)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have j4 : ‖iteratedFDeriv ℝ m (Z (idx (mu n))) (adQ (mu n))‖ ≤ C := hC n
  have jG := abo (tau (mu n))
  have hnat : n ≤ tau (mu n) := (Nat.le_add_right n M).trans (kB.id_le (mu n))
  have xaX : (n : ℝ) ≤ tau (mu n) := by exact_mod_cast hnat
  change (tau (mu n) : ℝ) <
    ‖iteratedFDeriv ℝ m (Z (idx (mu n))) (adQ (mu n))‖ at jG
  exact (hn.trans_le xaX).not_ge (jG.le.trans j4)
theorem pAb
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : V → L.limit.rS.carrier)
      (_hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
      (_hi : ∀ z, (mfderiv (𝓡 3) (𝓡 3) coordinate z).IsInvertible)
      (g : RiemannianMetric 3 V)
      (_hg : g.jd = (L.limit.flow.metric 0).c7 coordinate)
      (K : Set V) (_hK : IsCompact K) (m : ℕ),
      ∃ C : ℝ, ∀ᶠ k in atTop,
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
        let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
        let f : V → cZ := fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
        ∀ z ∈ K, ‖iteratedFDeriv ℝ m (pullback ℝ f (azz G)) z‖ ≤ C := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate hc hi g hg K hK m
  exact pzL P E t x ht hR hd L
    coordinate hc hi g hg K hK m (ContinuousLinearMap.fst ℝ V ℝ)
end
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g₀ : k5} (G : ao0 g₀)
theorem w4F {t : ℝ}
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (G.flow.metric t).inner x u v)
    (hcomplete : mC (G.flow.metric t)) {r : ℝ} (hr : 0 < r) :
    eUm G t r =
      cuW (G.flow.metric t) nY hcomplete
        (acJ (G.flow.metric t) r) * aUO (G.flow.metric t) r := by
  let g := G.flow.metric t
  have hpos : 0 < acJ g r := by
    simpa only [aXq] using (aRr g) hr
  have hinv : (aAl g nY hcomplete).symm
      (acJ g r) = r :=
    (aAl g nY hcomplete).symm_apply_apply r
  rw [eUm,
    lRD (G.flow.connection t) nY hr,
    pyc g nY hcomplete hpos, hinv]
  unfold aUO
  change -(2 * a0W g r) / Real.sqrt (ai8 g r) =
    -2 * (a0W g r / ai8 g r) *
      Real.sqrt (ai8 g r)
  field_simp [(az8 g r).ne',
    (Real.sqrt_pos.mpr (az8 g r)).ne']
  rw [Real.sq_sqrt (az8 g r).le]
theorem w3u {t : ℝ}
    (ht : t ∈ Ioo 0 G.lifetime)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (G.flow.metric t).inner x u v)
    (hcomplete : mC (G.flow.metric t)) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s => acJ (G.flow.metric s) r)
      (cJO (G.flow.metric t) nY hcomplete
        (acJ (G.flow.metric t) r)) t := by
  let g := G.flow.metric t
  have hint : (∫ a in (0 : ℝ)..r, eUm G t a) =
      cJO g nY hcomplete (acJ g r) := by
    calc
      _ = ∫ a in (0 : ℝ)..r,
          cuW g nY hcomplete (acJ g a) *
            aUO g a := intervalIntegral.integral_congr_Ioo_of_le hr
              (fun a ha => w4F G nY hcomplete ha.1)
      _ = _ := by
        have hh := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := r)
          (fun a _ => bGj g a)
          (b2l g).continuous.sqrt.continuousOn
          (jQ3 g nY hcomplete).continuous
        simpa only [aXq, cJO, Function.comp_apply,
          aUO] using hh
  rw [← hint]
  exact w38 G ht hr
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
local notation "M04.ricci_symm" => PoincareMT.aaH.ricci_symm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
variable {g : RiemannianMetric 3 cZ} (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY
theorem w42 (r : ℝ) (u v : cZ) :
    D.e4 (r • e 2) u v =
      D.e4 (r • e 2) (e 0) (e 0) * (u 0 * v 0 + u 1 * v 1) +
        D.e4 (r • e 2) (e 2) (e 2) * (u 2 * v 2) := by
  let p := r • e 2
  let B : cZ →ₗ[ℝ] cZ →ₗ[ℝ] ℝ := M13.a9V D p
  have hsymm (a b : cZ) : B a b = B b a := M04.ricci_symm D p a b
  have alH (s : ℝ) (a b : cZ) :
      B (aav (bTZ s) a)
        (aav (bTZ s) b) = B a b := by
    let f := fmo (bTZ s)
    have hf : ame g g f 1 := by
      intro x u v
      change g.inner (aav (bTZ s) x)
        (mfderiv (𝓡 3) (𝓡 3) (aav (bTZ s)) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav (bTZ s)) x v) =
          1 * g.inner x u v
      simpa only [one_mul] using nY (bTZ s) x u v
    have hh := M13.cGE g g f 1 (by norm_num) hf D D p a b
    change D.e4 (aav (bTZ s) p)
      (mfderiv (𝓡 3) (𝓡 3) (aav (bTZ s)) p a)
      (mfderiv (𝓡 3) (𝓡 3) (aav (bTZ s)) p b) = _ at hh
    rw [cJG] at hh
    change D.e4 (aav (bTZ s) (r • e 2))
      (aav (bTZ s) a)
      (aav (bTZ s) b) = _ at hh
    rw [pyF] at hh
    exact hh
  have h20 : B (e 2) (e 0) = 0 := by
    have h := alH Real.pi (e 2) (e 0)
    simp only [itM, gGs, Real.cos_pi, Real.sin_pi,
      neg_one_smul, zero_smul, add_zero, map_neg] at h
    linarith only [h]
  have h21 : B (e 2) (e 1) = 0 := by
    have h := alH Real.pi (e 2) (e 1)
    simp only [itM, jRb, Real.cos_pi, Real.sin_pi,
      neg_zero, zero_smul, neg_one_smul, zero_add, map_neg] at h
    linarith only [h]
  have h01 : B (e 0) (e 1) = 0 := by
    have h := alH (Real.pi / 2) (e 0) (e 1)
    simp only [gGs, jRb, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add, neg_one_smul, add_zero,
      map_neg, hsymm (e 1) (e 0)] at h
    linarith only [h]
  have h11 : B (e 1) (e 1) = B (e 0) (e 0) := by
    have h := alH (Real.pi / 2) (e 0) (e 0)
    simpa only [gGs, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add] using h
  have h02 : B (e 0) (e 2) = 0 := (hsymm _ _).trans h20
  have h12 : B (e 1) (e 2) = 0 := (hsymm _ _).trans h21
  have h10 : B (e 1) (e 0) = 0 := (hsymm _ _).trans h01
  have hexp (a : cZ) : a = a 0 • e 0 + a 1 • e 1 + a 2 • e 2 := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.single]
  change B u v = B (e 0) (e 0) * _ + B (e 2) (e 2) * _
  calc
    _ = B (u 0 • e 0 + u 1 • e 1 + u 2 • e 2)
        (v 0 • e 0 + v 1 • e 1 + v 2 • e 2) := by rw [← hexp u, ← hexp v]
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h20, h21, h01, h02, h12, h10, h11, mul_zero, zero_add, add_zero]
      ring
theorem w4V
    (hsec : D.ahW) {r : ℝ} (hr : 0 < r)
    {v : cZ} (hv : v ≠ 0) (aag : D.e4 (r • e 2) v v = 0) :
    a0W g r = 0 := by
  have hk := gGk D nY hsec hr
  apply le_antisymm _ hk
  by_contra hn
  have hK : 0 < a0W g r := lt_of_not_ge hn
  have ha : 0 ≤ cB5 g r := by
    have hh := hsec (r • e 2) (e 0) (e 1)
    rw [(eUj D nY hr).1] at hh
    exact nonneg_of_mul_nonneg_right hh (a1W g r)
  have aTm : 0 < D.e4 (r • e 2) (e 0) (e 0) := by
    rw [pyg D nY hr]
    exact add_pos_of_nonneg_of_pos ha
      (div_pos (mul_pos (a1W g r) hK) (az8 g r))
  have ads : 0 < D.e4 (r • e 2) (e 2) (e 2) := by
    rw [lRD D nY hr]
    positivity
  rw [w42 D nY] at aag
  have pyG := mul_nonneg aTm.le (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)))
  have hn2 := mul_nonneg ads.le (sq_nonneg (v 2))
  have d5Z : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show D.e4 (r • e 2) (e 0) (e 0) *
      (v 0 ^ 2 + v 1 ^ 2) = 0 by nlinarith only [aag, pyG, hn2])).resolve_left aTm.ne'
  have w43 : v 2 ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show D.e4 (r • e 2) (e 2) (e 2) * v 2 ^ 2 = 0 by
      nlinarith only [aag, pyG, hn2])).resolve_left ads.ne'
  have hz0 : v 0 = 0 := by nlinarith only [d5Z, sq_nonneg (v 1)]
  have hz1 : v 1 = 0 := by nlinarith only [d5Z, sq_nonneg (v 0)]
  have hz2 : v 2 = 0 := by nlinarith only [w43]
  apply hv
  ext i
  fin_cases i <;> simp [hz0, hz1, hz2]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (P : kD.{0}) {g₀ : k5}
  (G : ao0 g₀)
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
noncomputable def bea (t s : ℝ) : ℝ :=
  if ht : t ∈ Ico 0 G.lifetime then
    (aAl (G.flow.metric t) (nY t ht) (G.complete P ht)).symm s
  else 0
theorem fmk {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) (s : ℝ) :
    bea P G nY t s =
      (aAl (G.flow.metric t) (nY t ht) (G.complete P ht)).symm s := by
  simp only [bea, dif_pos ht]
theorem ewD {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) (s : ℝ) :
    acJ (G.flow.metric t) (bea P G nY t s) = s := by
  rw [fmk P G nY ht]
  exact (aAl (G.flow.metric t) (nY t ht)
    (G.complete P ht)).apply_symm_apply s
theorem itE {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime) (hs : 0 < s) :
    0 < bea P G nY t s := by
  rw [fmk P G nY ht]
  exact chC (G.flow.metric t) (nY t ht) (G.complete P ht) hs
theorem pxU {p : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 G.lifetime) :
    ContDiffAt ℝ ∞ (Function.uncurry (bea P G nY)) p := by
  have hpG : p.1 ∈ Ico 0 G.lifetime := ⟨hp.1.le, hp.2⟩
  let r := bea P G nY p.1 p.2
  let H (z : (ℝ × ℝ) × ℝ) := acJ (G.flow.metric z.1.1) z.2 - z.1.2
  have hH : ContDiffAt ℝ ∞ H (p, r) :=
    ((pxV G (p := (p.1, r)) hp).comp (p, r)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hvalue : H (p, r) = 0 := by
    dsimp only [H, r]
    rw [ewD P G nY hpG, sub_self]
  let b := Real.sqrt (ai8 (G.flow.metric p.1) r)
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr
    (az8 (G.flow.metric p.1) r)).ne'
  have hpart : fderiv ℝ H (p, r) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ b := by
    have hd := (hH.differentiableAt (by simp)).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right p r)
    have hs : HasDerivAt (fun a => H (p, a)) b r :=
      (bGj (G.flow.metric p.1) r).sub_const p.2
    exact hd.unique hs.hasFDerivAt
  have hinv : (fderiv ℝ H (p, r) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hpart]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ b⁻¹)
    · apply ContinuousLinearMap.ext
      intro a
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, ContinuousLinearMap.id_apply]
      field_simp [hb]
    · apply ContinuousLinearMap.ext
      intro a
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, ContinuousLinearMap.id_apply]
      field_simp [hb]
  let q := hH.implicitFunction (by simp) hinv
  have hq : ContDiffAt ℝ ∞ q p := hH.contDiffAt_implicitFunction (by simp) hinv
  have heq : ∀ᶠ z in 𝓝 p, H (z, q z) = 0 := by
    simpa only [hvalue] using hH.eventually_apply_implicitFunction (by simp) hinv
  have htime : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.1 ∈ Ioo 0 G.lifetime :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  apply hq.congr_of_eventuallyEq
  filter_upwards [heq, htime] with z hz hzt
  have w4x : z.1 ∈ Ico 0 G.lifetime := ⟨hzt.1.le, hzt.2⟩
  apply (aRr (G.flow.metric z.1)).injective
  dsimp only [Function.uncurry]
  rw [ewD P G nY w4x]
  change acJ (G.flow.metric z.1) (q z) - z.2 = 0 at hz
  exact (sub_eq_zero.mp hz).symm
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab0L
    {α β : Type*}
    (e : α → Qa X0 V3)
    (d : β → Qa X0 V3) :
    cMU (Fin 0) (Fin 3) L0 e d := by
  intro hcard jG hd hI hJ phi jw kZ aro
  obtain ⟨F⟩ := aro
  rcases ab0M
      e d hI hd phi jw F with
    f1W | cs0
  · exact f1W
  obtain ⟨psi, aad, rp6, rp7, R, a, b, hab, hR, hIR, hcover, afn,
    aqt⟩ := cs0
  have hnot : ¬ c5Z
      e R psi := by
    apply ab0N psi
      (cxn psi (frontier R)) hcover (fun _ => rfl)
      a b hab
    intro x hx
    obtain ⟨hP, hconn, hIP, hPR, S₀, S₁, hS₀, hS₁, x₀, x₁,
      m9r, m9s, hdis, b8b, bY8,
      kpG, kpH, b2m, b5E, ijt, iiH, eVu,
      k, hcomm, H, hzero, hone, cW, hrest⟩ := aqt x hx
    refine ⟨S₀, H.symm, ?_, ?_, ?_⟩
    · intro z
      have hzP : (z : X0) ∈ frontier R ↔ (z : X0) ∈ frontier
          (connectedComponentIn R x) := hPR z
      rw [hzP]
      have heq : (H (H.symm z) : X0) = z := congrArg Subtype.val (H.apply_symm_apply z)
      rw [← heq]
      simpa using cW (H.symm z).1 (H.symm z).2
    · intro z hz
      have hw : H.symm z = ((H.symm z).1, (0 : unitInterval)) := by
        ext <;> simp [hz]
      have heq : H ((H.symm z).1, (0 : unitInterval)) = z := by
        rw [← hw]
        exact H.apply_symm_apply z
      have hzero' : (H ((H.symm z).1, (0 : unitInterval)) : X0) =
          ((H.symm z).1 : X0) := hzero (H.symm z).1
      rw [← congrArg Subtype.val heq, hzero']
      exact ijt (H.symm z).1 (H.symm z).1.property
    · intro z hz
      have hw : H.symm z = ((H.symm z).1, (1 : unitInterval)) := by
        ext <;> simp [hz]
      have heq : H ((H.symm z).1, (1 : unitInterval)) = z := by
        rw [← hw]
        exact H.apply_symm_apply z
      have hzS₁ : (z : X0) ∈ S₁ := by
        rw [← hone]
        exact ⟨(H.symm z).1, congrArg Subtype.val heq⟩
      exact iiH (z : X0) hzS₁
  exact False.elim (hnot afn)
theorem ab0J
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hι : Fintype.card ι = 0) (hκ : Fintype.card κ = 3)
    (e : α → Qa (lY ι κ Λ) V3)
    (d : β → Qa (lY ι κ Λ) V3) :
    cMU ι κ Λ e d := by
  intro _ _ hd hI hJ phi jw kZ ⟨F⟩
  classical
  let τ : Fin 0 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let σ : Fin 3 ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  obtain ⟨h, g, psi, hR, hg, hB, hconj, hd', hI', hJ', aad, a3J, hF'⟩ :=
    m7M τ σ L0 Λ e d hd hI hJ phi jw kZ F
  obtain ⟨f, hf, ⟨Hf⟩, _⟩ := ab0L _ _
    (by simp) (by simp) hd' hI' hJ' psi aad a3J hF'
  exact m7N h g hR hg hB phi psi hconj F f hf Hf
end PoincareMT.aY
end
