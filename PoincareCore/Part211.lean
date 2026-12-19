/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.Prod
import PoincareCore.Part206
import PoincareCore.Part207
import PoincareCore.Part208
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TendstoUniformlyOn
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => IsCompact
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => HasCompactSupport
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => ContDiff
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => MeasurableSpace
local notation:max "Qs" => PreconnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem ylC
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {origin a : ℝ} (ha : a ≤ 0)
    (hJ : Icc (origin + a) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty)
    (initial : rJ F (F.slice origin) origin 1 (Icc 0 0) U)
    (z5 : ∀ h x, x ∈ U → HEq (initial.forward 0 h x) x)
    (afW : ∀ c (hc : c ∈ Ioc a 0)
      (e : rJ F (F.slice origin) origin 1 (Icc c 0) U),
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) →
      ∀ (hT : origin + c / 1 ∈ F.lG)
        [Nonempty (F.slice (origin + c / 1)).carrier],
        e.forward c ⟨le_rfl, hc.2⟩ '' U ⊆
          interior (F.event (origin + c / 1) hT).at5) :
    ∃ e : rJ F (F.slice origin) origin 1 (Icc a 0) U,
      ∀ h x, x ∈ U → HEq (e.forward 0 h x) x := by
  classical
  let events : Set ℝ := (fun s : ℝ => origin + s / 1) ⁻¹' F.lG
  let Q : ℝ → Prop := fun c =>
    ∃ e : rJ F (F.slice origin) origin 1 (Icc c 0) U,
      ∀ h x, x ∈ U → HEq (e.forward 0 h x) x
  have htime : Icc (origin + a / 1) (origin + 0 / 1) ⊆ F.vO := by
    simpa only [div_one, add_zero] using hJ
  have lB : StrictMono (fun s : ℝ => origin + s / 1) := by
    intro s t hst
    simpa only [div_one, add_comm] using add_lt_add_left hst origin
  have hfinite : (events ∩ Ioc a 0).Finite := by
    have hf := F.chl isCompact_Icc htime
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  apply fWW ha hfinite Q ⟨initial, z5⟩
  · intro s hs t ht hst hfree hQt
    rcases lt_or_eq_of_le hst with hst | rfl
    · obtain ⟨e, he⟩ := hQt
      have cQ : Icc (origin + s / 1) (origin + t / 1) ⊆ F.vO := by
        intro z hz
        exact htime ⟨(lB.monotone hs.1).trans hz.1,
          hz.2.trans (lB.monotone ht.2)⟩
      have aGM : Disjoint F.lG
          (Ioc (origin + s / 1) (origin + t / 1)) := by
        apply Set.disjoint_left.mpr
        intro z hz hzI
        have hze : z - origin ∈ events := by
          simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
        exact Set.disjoint_left.mp hfree hze
          (by simp only [div_one] at hzI; constructor <;> linarith [hzI.1, hzI.2])
      obtain ⟨E, hE⟩ := fmO e hU ht.2
        hst cQ aGM
      refine ⟨E, ?_⟩
      intro h x hx
      rw [hE 0 ⟨ht.2, le_rfl⟩ h x]
      exact he _ x hx
    · exact hQt
  · intro c hc hQc
    obtain ⟨e, he⟩ := hQc
    obtain ⟨x, hx⟩ := hne
    let : Nonempty (F.slice (origin + c / 1)).carrier :=
      ⟨e.forward c ⟨le_rfl, hc.2.2⟩ x⟩
    have hT : origin + c / 1 ∈ F.lG := hc.1
    let event := F.event (origin + c / 1) hT
    let d := max a (event.kQ - origin)
    have had : a ≤ d := le_max_left _ _
    have hdc : d < c := by
      apply max_lt hc.2.1
      have ht := event.ag9
      simp only [div_one] at ht
      linarith
    have hd : event.kQ ≤ origin + d / 1 := by
      have h := le_max_right a (event.kQ - origin)
      dsimp only [d]
      simpa only [div_one] using (show event.kQ ≤ origin +
        max a (event.kQ - origin) by linarith)
    obtain ⟨E, hE⟩ := ylJ P ab5 e hU
      hc.2.2 hdc hT hd (afW c hc.2 e he hT)
    refine ⟨d, ⟨had, hdc.le⟩, hdc, E, ?_⟩
    intro h y hy
    rw [hE 0 ⟨hc.2.2, le_rfl⟩ h y]
    exact he _ y hy
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff BigOperators Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem mav {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0)
    (i : Fin 3) : (1 / 4 : ℝ) ≤ cnn t i := by
  have hp : 0 < 2 * (1 - t) := by linarith [ht.2]
  have hb : (1 / 4 : ℝ) ≤ (2 * (1 - t))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hp]
    linarith [ht.1]
  fin_cases i
  · exact hb
  · exact hb
  · norm_num [cnn]
theorem yqG {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) {r : ℕ}
    (q : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) (a : Fin r → Fin 3) :
    (T a) ^ 2 ≤ (4 : ℝ) ^ r * akP t
      (chartAt E₂ q) (chartAt E₂ q q, s) T := by
  have aiL : (1 / 4 : ℝ) ^ r ≤ ∏ i, cnn t (a i) := by
    calc
      (1 / 4 : ℝ) ^ r = ∏ _i : Fin r, (1 / 4 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun i _ => mav ht (a i))
  have hbound : (1 / 4 : ℝ) ^ r * (T a) ^ 2 ≤
      akP t (chartAt E₂ q) (chartAt E₂ q q, s) T := by
    rw [dEi (ht.2.trans_lt (by norm_num))]
    apply (mul_le_mul_of_nonneg_right aiL (sq_nonneg _)).trans
    apply Finset.single_le_sum _ (Finset.mem_univ a)
    intro b _
    exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      (by linarith [mav ht (b i)])) (sq_nonneg _)
  calc
    (T a) ^ 2 = (4 : ℝ) ^ r * ((1 / 4 : ℝ) ^ r * (T a) ^ 2) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
theorem yqH {t : ℝ} (ht : t < 1)
    (B : abl) {k order : ℕ} (hk : k ≤ order)
    (z : e8) :
    akP t (chartAt E₂ z.1)
      (chartAt E₂ z.1 z.1, z.2)
      (abt t (chartAt E₂ z.1) B k
        (chartAt E₂ z.1 z.1, z.2)) ≤ ah1 t B order z := by
  unfold ah1
  apply Finset.single_le_sum (f := fun j =>
    akP t (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2)
      (abt t (chartAt E₂ z.1) B j
        (chartAt E₂ z.1 z.1, z.2)))
  · intro j _
    exact mau ht z.1 z.2 _
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
theorem pHB {epsilon t : ℝ} (hepsilon : 0 ≤ epsilon)
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) {B : abl}
    (hB : acF epsilon t B) {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin (2 + k) → Fin 3) :
    ‖a4B (b2e t B) z.1 z.2 k a 0‖ ≤
      (2 : ℝ) ^ (2 + k) * epsilon := by
  have ht1 : t < 1 := ht.2.trans_lt (by norm_num)
  obtain ⟨bound, hbound, nQ⟩ := hB.2
  have hs := (yqG ht z.1 z.2
    (abt t (chartAt E₂ z.1) B k
      (chartAt E₂ z.1 z.1, z.2)) a).trans
    (mul_le_mul_of_nonneg_left
      ((yqH ht1 B hk z).trans ((nQ z hz).trans hbound.le))
      (by positivity))
  simp only [a4B, gE7 ht1,
    map_zero, zero_add, Real.norm_eq_abs]
  rw [aVm] at hs
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (2 : ℝ) ^ (2 + k) * epsilon)).mp
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm (2 + k) 2, pow_mul]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact hs
theorem jYV {epsilon t : ℝ}
    {B : abl} (hB : akJ epsilon B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qn ℝ ∞ (a4B (b2e t B)
      z.1 z.2 k a) 0 := by
  induction k with
  | zero =>
      have hc : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
        rw [← aVm z.1]
        exact (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
      have hp : (chartAt E₂ z.1).target ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ ∈
          𝓝 ((0 : E₂), z.2) :=
        ((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hc, hz⟩
      have hb := (hB z.1 (a 0) (a 1)).contDiffAt hp
      have acN := (fUV t z.1 (a 0) (a 1)).contDiffAt
        (x := ((0 : E₂), z.2))
      have ha : Qn ℝ ∞
          (fun p : E₃ => aqK p + (0, z.2)) 0 :=
        aqK.contDiff.contDiffAt.add contDiffAt_const
      have heq : a4B (b2e t B) z.1 z.2 0 a =
          fun p : E₃ => vh B (chartAt E₂ z.1)
            (aqK p + (0, z.2)) (a 0) (a 1) -
            ab6 t (chartAt E₂ z.1)
              (aqK p + (0, z.2)) (a 0) (a 1) := by
        funext p
        simp only [a4B, abt,
          gE6]
        ring
      rw [heq]
      have hd : Qn ℝ ∞ (fun p =>
          vh B (chartAt E₂ z.1) p (a 0) (a 1) -
            ab6 t (chartAt E₂ z.1) p (a 0) (a 1))
          (aqK 0 + (0, z.2)) := by
        simpa only [map_zero, zero_add] using hb.sub acN
      exact hd.comp 0 ha
  | succ k ih =>
      rw [show a4B (b2e t B) z.1 z.2 (k + 1) a =
          fun p => fderiv ℝ (a4B (b2e t B)
            z.1 z.2 k (fun l => a l.succ)) p
              (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) -
            ∑ l : Fin (2 + k), ∑ b : Fin 3,
              bP6 b (a 0) (a l.succ) p *
                a4B (b2e t B) z.1 z.2 k
                  (Function.update (fun m => a m.succ) l b) p from
        funext (jR6 _ z.1 z.2 k a)]
      apply ContDiffAt.sub
      · exact ((ih _).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      · exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
          (fmE b (a 0) (a l.succ)).contDiffAt.mul (ih _)
end PoincareMT.M45
end
section
open Set
open scoped Manifold ContDiff BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
def drg {r : ℕ} (a : Fin r → Fin 3) : ℝ :=
  ∏ i, bGr (a i)
@[simp] theorem ypp {r : ℕ} (a : Fin r → Fin 3) :
    drg a ^ 2 = 1 := by
  simp only [drg, ← Finset.prod_pow, jYQ,
    Finset.prod_const_one]
theorem ypq {r : ℕ} (a : Fin (r + 1) → Fin 3) :
    drg a = bGr (a 0) *
      drg (fun i => a i.succ) :=
  Fin.prod_univ_succ _
theorem ypr {r : ℕ} (a : Fin r → Fin 3) (i : Fin r) (j : Fin 3) :
    drg (Function.update a i j) =
      bGr (a i) * bGr j * drg a := by
  classical
  have hu : (fun k => bGr (Function.update a i j k)) =
      Function.update (fun k => bGr (a k)) i
        (bGr j) := by
    funext k
    by_cases h : k = i <;> simp [h]
  unfold drg
  rw [hu, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => bGr (a k))
    (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  symm
  calc
    _ = bGr (a i) ^ 2 *
        (bGr j * ∏ x ∈ Finset.univ.erase i,
          bGr (a x)) := by ring
    _ = _ := by rw [jYQ, one_mul]
theorem yps (c : ℝ) (f : V → ℝ) (p : V) (a : Fin 3) :
    fderiv ℝ (fun q => c * f (cTQ q)) p
        (oK a) =
      c * bGr a *
        fderiv ℝ f (cTQ p) (oK a) := by
  change fderiv ℝ (c • (f ∘ cTQ)) p
    (oK a) = _
  rw [fderiv_const_smul_field, Pi.smul_apply,
    cTQ.comp_right_fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change c * fderiv ℝ f (cTQ p)
    (cTQ (oK a)) = _
  rw [yo0, map_smul]
  simp only [smul_eq_mul]
  ring
theorem ypt {t : ℝ} (ht : t < 1)
    (theta : aZ) {r : ℕ} (T : V → (Fin r → Fin 3) → ℝ)
    (p : V) (a : Fin (r + 1) → Fin 3) :
    awk t (chartAt E₂ theta)
        (fun q b => drg b * T (cTQ q) b) p a =
      drg a * awk t (chartAt E₂ theta) T
        (cTQ p) a := by
  unfold awk
  dsimp only
  rw [yps (drg (fun i => a i.succ))
    (fun q => T q (fun i => a i.succ)), ypq, mul_sub]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [yo2 ht, ypr]
    calc
      _ = (bGr j ^ 2 * bGr (a i.succ) ^ 2) *
          (bGr (a 0) * drg (fun k => a k.succ) *
            (akc t (chartAt E₂ theta)
                (cTQ p) j (a 0) (a i.succ) *
              T (cTQ p)
                (Function.update (fun k => a k.succ) i j))) := by ring
      _ = _ := by rw [jYQ, jYQ, one_mul, one_mul]
theorem ypu {t : ℝ} (ht : t < 1)
    (B : abl) (hB : ∀ z, IsBilinearMap ℝ (B z))
    (theta : aZ) (k : ℕ) :
    abt t (chartAt E₂ theta) (fo0 B) k =
      fun p a => drg a *
        abt t (chartAt E₂ theta) B k
          (cTQ p) a := by
  induction k with
  | zero =>
      funext p a
      simp only [abt, p0l B hB,
        drg]
      rw [Fin.prod_univ_two (fun i : Fin 2 => bGr (a i))]
      rw [yo1 t theta p]
      ring
  | succ k ih =>
      simp only [abt, ih]
      funext p a
      exact ypt ht theta _ p a
theorem ypv {t : ℝ} (ht : t < 1) {r : ℕ}
    (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP t (chartAt E₂ theta)
        (chartAt E₂ theta theta, s) (fun a => drg a * T a) =
      akP t (chartAt E₂ theta)
        (chartAt E₂ theta theta, -s) T := by
  rw [dEi ht,
    dEi ht]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_pow, ypp, one_mul]
theorem ypw {t : ℝ} (ht : t < 1)
    (B : abl) (hB : ∀ z, IsBilinearMap ℝ (B z))
    (k : ℕ) (z : e8) :
    ah1 t (fo0 B) k z =
      ah1 t B k (bf3 z) := by
  unfold ah1
  dsimp only [bf3]
  apply Finset.sum_congr rfl
  intro j _
  rw [ypu ht B hB]
  exact ypv ht z.1 z.2 _
theorem ypx {epsilon : ℝ} (B : abl)
    (hB : ∀ z, IsBilinearMap ℝ (B z)) (hs : akJ epsilon B) :
    akJ epsilon (fo0 B) := by
  intro theta a b
  simp only [p0l B hB]
  apply contDiffOn_const.mul
  apply (hs theta a b).comp cTQ.contDiff.contDiffOn
  intro p hp
  exact ⟨hp.1, by simpa only [jYP] using
    (show          -p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)⟩
theorem ypy {epsilon t : ℝ} (ht : t < 1)
    (B : abl) (hB : ∀ z, IsBilinearMap ℝ (B z))
    (lZ : acF epsilon t B) :
    acF epsilon t (fo0 B) := by
  refine ⟨ypx B hB lZ.1, ?_⟩
  obtain ⟨bound, hbound, qO⟩ := lZ.2
  refine ⟨bound, hbound, fun z hz => ?_⟩
  rw [ypw ht B hB]
  apply qO
  exact ⟨by dsimp [bf3]; linarith [hz.2],
    by dsimp [bf3]; linarith [hz.1]⟩
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qe E₃ M] [Qh (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem xeY (g₀ : k5)
    (N : d9 g)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : y ∈ bcF g₀ (apN g₀ N.epsilon) ''
      {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 3)}) :
    1 ≤ blf g₀ N y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hA := g₀.s9.radius_pos
  have aao : acJ g₀ ‖x‖ ≤ g₀.s9.radius + 3 := by
    simpa only [Set.mem_ofPred_eq, cht, ENNReal.ofReal_le_ofReal_iff
      (by linarith only [hA] : 0 ≤ g₀.s9.radius + 3)] using hx
  have hball : x ∈ g₀.metric.ball 0 (g₀.s9.radius + 5) :=
    (pBN g₀ (by linarith only [hA]) x).mpr (by linarith only [aao])
  have eRn := gGN g₀
    (by linarith only [hA] : 0 < g₀.s9.radius + 5)
    (jRV g₀ N).le hball
  change 1 ≤ g₀.s9.radius + 4 -
    acJ g₀ ‖asw g₀ _ (bcF g₀ _ x)‖
  rw [dUt g₀ _ eRn]
  linarith only [aao]
theorem xe3 (g₀ : k5) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ g₀.s9.radius ∧
      ∃ q0 : ℝ, 100 * (g₀.s9.radius + 4) ^ 2 < q0 ∧
        ∀ q : ℝ, q0 ≤ q → ∃ C0 : ℝ, 100 * q < C0 ∧
          ∀ C : ℝ, C0 ≤ C → ∃ delta : ℝ, 0 < delta ∧
          ∀ {M : Type u} [Qc M] [Qe E₃ M] [Qh (𝓡 3) ∞ M]
            {g : RiemannianMetric 3 M} (N : d9 g)
            (j8 : aoH g₀ < N.epsilon⁻¹), N.epsilon ≤ delta →
          ∀ (aaY : 0 < N.connection.aF N.center)
            (jh : 0 < 1 - 6 * N.epsilon)
            (D : aO
              (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr)),
          (∀ y : azR.{u} g₀ (apN g₀ N.epsilon),
            1 ≤ blf g₀ N y → ∀ a b : Qf (𝓡 3) y,
            aO.afl
              (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr) y a b →
            0 < D.oH y a b) ∧
          (∀ t : ℝ, dpS N.connection t N.carrier → aUJ D t) ∧
          ((∀ x ∈ N.carrier, ∀ a b : Qf (𝓡 3) x,
            aO.afl g x a b →
              0 < N.connection.oH x a b) →
            ∀ y : azR.{u} g₀ (apN g₀ N.epsilon),
            ∀ a b : Qf (𝓡 3) y,
            aO.afl
              (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr) y a b →
              0 < D.oH y a b) := by
  obtain ⟨r, hr, hrA, q0, hq0, hcap⟩ := xgh g₀
  refine ⟨r, hr, hrA, max q0 8, hq0.trans_le (le_max_left _ _), ?_⟩
  intro q hq
  have hq8 : 8 ≤ q := (le_max_right q0 8).trans hq
  have hqpos : 0 < q := by linarith only [hq8]
  obtain ⟨C0, hC0, aNA⟩ := xgi q hq8
  refine ⟨C0, hC0, ?_⟩
  intro C hC
  have hCpos : 0 < C := by linarith only [hC0, hC, hqpos]
  obtain ⟨lD7, hdP, hpure⟩ := hcap q ((le_max_left q0 8).trans hq) C hCpos
  obtain ⟨jKT, hdT, aNA⟩ := aNA C hC
  refine ⟨min lD7 jKT, lt_min hdP hdT, ?_⟩
  intro M _ _ _ g N j8 cQ aaY jh D
  let H := a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr
  let J := cuY g₀ N j8 (1 - 6 * N.epsilon) jh
  obtain ⟨DJ⟩ := c7v J
  have adx (y : azR.{u} g₀ (apN g₀ N.epsilon))
      (hy0 : 0 < blf g₀ N y) (hy2 : blf g₀ N y < 2) :=
    aNA g₀ N j8 (cQ.trans (min_le_right _ _)) r aaY jh hr hrA D DJ y hy0 hy2
  have hinner (y : azR.{u} g₀ (apN g₀ N.epsilon))
      (hy : 1 ≤ blf g₀ N y) (a b : Qf (𝓡 3) y)
      (hab : aO.afl H y a b) : 0 < D.oH y a b := by
    by_cases hy2 : blf g₀ N y < 2
    · exact (adx y (by linarith only [hy]) hy2).2.2.2.2 hy a b hab
    · have hrad : acJ g₀ ‖asw g₀ _ y‖ ≤
          g₀.s9.radius + 2 := by
        change ¬g₀.s9.radius + 4 -
          acJ g₀ ‖asw g₀ _ y‖ < 2 at hy2
        linarith only [hy2]
      exact hpure M g N j8 (1 - 6 * N.epsilon) aaY jh
        (cQ.trans (min_le_left _ _)) D y hrad a b hab
  have ad6 (y : azR.{u} g₀ (apN g₀ N.epsilon))
      (hy0 : 0 < blf g₀ N y) (hy1 : blf g₀ N y < 1) :
      0 ≤ D.aF y ∧
      N.connection.aF (aHX g₀ N y) ≤ D.aF y ∧
      D.agn y ≤
        N.connection.agn (aHX g₀ N y) := by
    have h := adx y hy0 (by linarith only [hy1])
    obtain ⟨hR, hN, _⟩ := lT2 g₀ N j8
      (1 - 6 * N.epsilon) jh DJ (y := y) (by linarith only [hy1])
    refine ⟨(by positivity : 0 ≤ N.connection.aF N.center / 2).trans h.1, ?_, ?_⟩
    · have hb := h.2.1
      rw [hR, ← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul] at hb
      exact hb
    · have hb := h.2.2.1
      rw [hN, ← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul] at hb
      exact hb
  refine ⟨hinner, ?_, ?_⟩
  · intro t ab5
    refine ⟨ab5.1, ?_, ?_⟩
    · intro y _
      by_cases hy0 : blf g₀ N y ≤ 0
      · rw [pBO g₀ N j8 C q (1 - 6 * N.epsilon) r
          aaY jh hr hqpos hrA D hy0]
        exact ab5.2.1 _ (dUv g₀ N j8 y)
      · apply xgj ab5.1
        by_cases hy1 : blf g₀ N y < 1
        · exact (ad6 y (lt_of_not_ge hy0) hy1).1
        · exact xgk D y
            (fun a b hab => (hinner y (le_of_not_gt hy1) a b hab).le)
    · intro y _ hneg
      by_cases hy0 : blf g₀ N y ≤ 0
      · rw [pBO g₀ N j8 C q (1 - 6 * N.epsilon) r
          aaY jh hr hqpos hrA D hy0,
          pBP g₀ N j8 C q (1 - 6 * N.epsilon) r
          aaY jh hr hqpos hrA D hy0]
        rw [pBP g₀ N j8 C q (1 - 6 * N.epsilon) r
          aaY jh hr hqpos hrA D hy0] at hneg
        exact ab5.2.2 _ (dUv g₀ N j8 y) hneg
      · by_cases hy1 : blf g₀ N y < 1
        · have h := ad6 y (lt_of_not_ge hy0) hy1
          exact xgl h.1 h.2.1 hneg h.2.2
            (ab5.2.2 _ (dUv g₀ N j8 y))
        · have hzero := xgm D y
            (fun a b hab => (hinner y (le_of_not_gt hy1) a b hab).le)
          exact (lt_irrefl (0 : ℝ) (hzero ▸ hneg)).elim
  · intro mo y a b hab
    by_cases hy0 : blf g₀ N y ≤ 0
    · exact xgn g₀ N j8 C q (1 - 6 * N.epsilon) r
        aaY jh hr hqpos hrA D mo hy0 a b hab
    · by_cases hy1 : blf g₀ N y < 1
      · have xgo := (lT2 g₀ N j8
          (1 - 6 * N.epsilon) jh DJ (y := y) (by linarith only [hy1])).2.2
          (mo _ (dUv g₀ N j8 y))
        exact (adx y (lt_of_not_ge hy0) (by linarith only [hy1])).2.2.2.1
          xgo a b hab
      · exact hinner y (le_of_not_gt hy1) a b hab
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Topology Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M32
variable {C : Type u} [Qc C]
  [Qe (Qa ℝ (Fin 2)) C] [Qh (𝓡 2) ∞ C]
  [T2Space C] [T3Space C] [ConnectedSpace C] [CompactSpace C]
  {M : Type v} [Qc M]
theorem xWu
    (g : RiemannianMetric 2 C) (D : aO g)
    (aeV : aC7 g D)
    (p : C) (hscalar : D.aF p = 1)
    (e : (C × ℝ) ≃ₜ M)
    (hno : ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding f) :
    ∃ a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C,
      ∀ (x : aZ) (u v : Qf (𝓡 2) x),
        g.inner (a x) (mfderiv (𝓡 2) (𝓡 2) a x u)
          (mfderiv (𝓡 2) (𝓡 2) a x v) =
            2 * (ady 2).inner x u v := by
  obtain ⟨_, q, hq, hsurj, hlocal, d7, eSm⟩ :=
    gCG g D aeV p
  have aiA (x : aZ) (u v : Qf (𝓡 2) x) :
      g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
        (mfderiv (𝓡 2) (𝓡 2) q x v) =
          2 * (ady 2).inner x u v := by
    simpa only [hscalar, one_mul] using d7 x u v
  rcases eSm with hinj | hanti
  · exact ⟨hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩, aiA⟩
  · exfalso
    obtain ⟨b, _⟩ := pQR q hq.continuous hanti
    let b' : aSh ≃ₜ C :=
      b.trans ((Homeomorph.setCongr hsurj.range_eq).trans (Homeomorph.Set.univ C))
    let f : aSh × Ioo (-1 : ℝ) 1 → M :=
      fun z => e (b' z.1, (z.2 : ℝ))
    have hf : IsOpenEmbedding f :=
      e.isOpenEmbedding.comp (b'.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    exact hno ⟨f, hf⟩
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.M32
open Set
open RiemannianMetric
open scoped Manifold ContDiff Bundle ENNReal _root_.Topology
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem xWU
    (P : c2Y.{u}) {T₀ : ℝ≥0∞}
    (L : akC.{u} (acV T₀))
    {T : ℝ} (hT : 0 < T) (hsub : Icc (-T) 0 ⊆ acV T₀)
    (γ : ℝ → L.carrier.carrier)
    (hγ : ∀ s t : ℝ,
      (L.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    let f := (L.flow.metric 0).aiH γ
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ f (γ 0) = 0 ∧
      ∀ t ∈ Icc (-T) 0,
        (L.flow.connection t).gradient f = (L.flow.connection 0).gradient f ∧
          aJ6 (L.flow.connection t) f ∧
            aIC (L.flow.connection t) f := by
  let : ConnectedSpace L.carrier.carrier := L.connectedSpace
  let f := (L.flow.metric 0).aiH γ
  have hneg : -T < 0 := by linarith
  have hnontrivial : (Icc (-T) (0 : ℝ)).Nontrivial :=
    ⟨-T, ⟨le_rfl, hneg.le⟩, 0, ⟨hneg.le, le_rfl⟩, hneg.ne⟩
  let F := Poincare.Geometry.bY.ad8.asr
    L.flow hsub ordConnected_Icc hnontrivial
  have hc : ∀ t ∈ Icc (-T) 0, mC (F.metric t) :=
    fun t ht => L.complete t (hsub ht)
  have hop : ∀ t ∈ Icc (-T) 0, ∀ x,
      (F.connection t).aaO x :=
    fun t ht x => L.au2 t (hsub ht) x
  obtain ⟨B, hB, hbound⟩ :=
    L.c2X (Icc (-T) 0) isCompact_Icc hsub
  have m5 : (L.flow.connection 0).bKS := by
    intro x v
    exact ((L.flow.connection 0).aH9
      (P.m04.acO 3 L.carrier.carrier (L.flow.metric 0) (L.flow.connection 0))
      x (L.au2 0 L.zero_mem x) v).1
  obtain ⟨hf, hu, _, hz, hfzero⟩ :=
    (L.flow.metric 0).gnN (L.flow.connection 0)
      (L.complete 0 L.zero_mem) m5 hγ
  refine ⟨hf, hfzero, ?_⟩
  exact bY.Splitting.lyg
    P.m04 (by norm_num) hneg F hc hop
    ⟨B, hB, fun t ht x => (le_abs_self _).trans (hbound t ht x)⟩ f hf hu hz
end PoincareMT.M32
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qr M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def cTD (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) :
    RiemannianMetric 3 (H.aej g9) :=
  if t = T then H.awp g9
  else (H.reference.flow.cAk (H.aej g9)).metric t
@[simp] theorem fZh (H : zX F T M)
    (g9 : kD.{u}) :
    H.cTD g9 T = H.awp g9 := by
  simp [cTD]
theorem jWw (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T) :
    H.cTD g9 t =
      (H.reference.flow.cAk (H.aej g9)).metric t := by
  simp only [cTD, if_neg ht]
theorem pSA
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) (p : ℝ × Qa ℝ (Fin 3))
    (hp : p.2 ∈ (extChartAt (𝓡 3) q).target) :
    (H.cTD g9 p.1).c7
        (extChartAt (𝓡 3) q).symm p.2 =
      H.jWA g9 (q : M) p := by
  by_cases ht : p.1 = T
  · simp only [cTD, jWA, ht]
    exact H.l4Z g9 q hp
  · rw [H.jWw g9 ht]
    simp only [jWA, if_neg ht]
    ext v w
    change ((H.reference.flow.cAk (H.aej g9)).metric p.1).inner
      ((extChartAt (𝓡 3) q).symm p.2)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2 v)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2 w) = _
    rw [bY.lhh,
      Poincare.Geometry.Manifold.ahV.a6g]
    change (H.reference.flow.metric p.1).inner ((extChartAt (𝓡 3) q).symm p.2 : M)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2 v)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p.2 w) =
      (H.reference.flow.metric p.1).inner ((extChartAt (𝓡 3) (q : M)).symm p.2)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : M)).symm p.2 v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : M)).symm p.2 w)
    rw [H.izs g9 q hp, H.jWy g9 q hp]
    rfl
theorem x0M
    (H : zX F T M) (g9 : kD.{u}) :
    RiemannianMetric.ahF (H.cTD g9)
      (Ioc H.reference.kQ T) := by
  apply aho.x06
  intro t ht q
  let p := extChartAt (𝓡 3) q q
  by_cases htT : t = T
  · subst t
    obtain ⟨s, r, _, hsT, hr, _, _, hcoeff⟩ :=
      H.x1g g9 q.property
    have hpoint : (T, p) ∈ Ioc s T ×ˢ Metric.ball (extChartAt (𝓡 3) (q : M) q) r :=
      ⟨⟨hsT, le_rfl⟩, Metric.mem_ball_self hr⟩
    have hlocal : Ioc s T ×ˢ Metric.ball (extChartAt (𝓡 3) (q : M) q) r ∈
        𝓝[Ioc H.reference.kQ T ×ˢ univ] (T, p) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          (continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds hsT)),
        mem_nhdsWithin_of_mem_nhds
          (continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds p hr))]
        with z hz hzs hzr
      exact ⟨⟨hzs, hz.1.2⟩, hzr⟩
    apply ((hcoeff (T, p) hpoint).mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds (I := 𝓡 3) q))]
        with z hz
      exact H.pSA g9 q z hz
    · exact H.pSA g9 q (T, p)
        (mem_extChartAt_target q)
  · have bLf : t < T := lt_of_le_of_ne ht.2 htT
    let G := Poincare.Geometry.bY.ad8.asr
      (H.reference.flow.cAk (H.aej g9))
      (Ioo_subset_Ico_self : Ioo H.reference.kQ T ⊆ Ico H.reference.kQ T)
      ordConnected_Ioo ⟨t, ⟨ht.1, bLf⟩, (t + T) / 2,
        ⟨by linarith [ht.1], by linarith⟩, by linarith⟩
    have hsmooth := G.cux isOpen_Ioo
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm q)
    have hpoint : (t, p) ∈ Ioo H.reference.kQ T ×ˢ (extChartAt (𝓡 3) q).target :=
      ⟨⟨ht.1, bLf⟩, mem_extChartAt_target q⟩
    apply ContDiffAt.contDiffWithinAt
    apply (hsmooth.contDiffAt
      ((isOpen_Ioo.prod (isOpen_extChartAt_target q)).mem_nhds hpoint)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds bLf)] with z hz
    rw [H.jWw g9 (ne_of_lt hz)]
    rfl
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI
structure bAX {g0 : k5}
    (A : brj g0) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  coefficients : ℝ × cZ → aaT 3
  smooth : Qp ℝ ∞ coefficients (Ioo 0 A.time ×ˢ univ)
  eUf : ∀ m K, Qj K → K ⊆ Ioo 0 A.time ×ˢ univ →
    Qb
      (fun k => iteratedFDeriv ℝ m
        (fun p : ℝ × cZ => A.coefficients (subsequence k) p.1 p.2))
      (iteratedFDeriv ℝ m coefficients) atTop K
theorem w0k {g0 : k5}
    (A : brj g0) (P : kD.{0}) :
    Nonempty (bAX A) := by
  obtain ⟨σ, hσ, F, hF, hconv⟩ := A.lQD P
  have hcompact (K : Set (ℝ × cZ)) (hK : Qj K)
      (hKΩ : K ⊆ Ioo 0 A.time ×ˢ univ) : ∃ i, K ⊆ A.dc6 i := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd)
      continuous_snd.continuousOn
    obtain ⟨i, hi⟩ := exists_nat_gt B
    refine ⟨i, ?_⟩
    intro p hp
    refine ⟨(hKΩ hp).1, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hB p hp]
  have hcover (p : ℝ × cZ) (hp : p ∈ Ioo 0 A.time ×ˢ univ) :
      ∃ i, p ∈ A.dc6 i := by
    obtain ⟨i, hi⟩ := hcompact {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    exact ⟨i, hi (mem_singleton p)⟩
  obtain ⟨G, hG, lQO⟩ := pwm
    (Ω := Ioo 0 A.time ×ˢ (univ : Set cZ))
    (A.iti) (fun _ _ hp => ⟨hp.1, mem_univ _⟩)
    hcover hcompact hF hconv
  exact ⟨{
    subsequence := σ
    strictMono := hσ
    coefficients := G
    smooth := hG
    eUf := lQO }⟩
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qc (aCD k)] [∀ k, Qe cZ (aCD k)]
  [∀ k, Qh (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A)
theorem lQR {K : Set (ℝ × cZ)}
    (hK : Qj K) (hKU : K ⊆ Ioo 0 A.time ×ˢ univ) :
    Qb
      (fun k p => A.coefficients (G.subsequence k) p.1 p.2) G.coefficients atTop K := by
  have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
    (𝕜 := ℝ) (F := aaT 3) (0 : Fin 0 → ℝ × cZ)
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    hev.comp_tendstoUniformlyOn (G.eUf 0 K hK hKU)
theorem itj {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    Tendsto (fun k => A.coefficients (G.subsequence k) t x) atTop
      (𝓝 (G.coefficients (t, x))) := by
  have h := G.lQR (K := {(t, x)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨ht, mem_univ x⟩)
  exact h.tendsto_at (x := (t, x)) (mem_singleton (t, x))
theorem lQS (m : ℕ) {K : Set (ℝ × cZ)}
    (hK : Qj K) (hKU : K ⊆ Ioo 0 A.time ×ˢ univ) :
    Qb
      (fun k p => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (fun x => G.coefficients (p.1, x)) p.2) atTop K := by
  apply lOX m
    (f := fun k p => A.coefficients (G.subsequence k) p.1 p.2) (g := G.coefficients)
  · have hsource := G.strictMono.tendsto_atTop.eventually
      (A.ewA _ (hK.image continuous_snd))
    filter_upwards [hsource] with k hk p hp
    exact (A.ebO (G.subsequence k)).contDiffAt
      ((isOpen_Ioo.prod (A.dEA (G.subsequence k))).mem_nhds
        ⟨(hKU hp).1, hk (mem_image_of_mem Prod.snd hp)⟩)
  · intro p hp
    exact G.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hKU hp))
  · exact G.eUf m K hK hKU
theorem fVX (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) t) x)
      atTop (𝓝 (iteratedFDeriv ℝ m (fun y => G.coefficients (t, y)) x)) := by
  have h := G.lQS m (K := {(t, x)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨ht, mem_univ x⟩)
  exact h.tendsto_at (x := (t, x)) (mem_singleton (t, x))
theorem lQN (P : kD.{0})
    {K : Set cZ} (hK : Qj K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 A.time, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => G.coefficients (t, y)) x -
        iteratedFDeriv ℝ m aEB.jd x‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := A.lQh P hK m
  refine ⟨C, hC, ?_⟩
  intro t ht x hx
  apply le_of_tendsto ((G.fVX m ht x).sub tendsto_const_nhds).norm
  filter_upwards [G.strictMono.tendsto_atTop.eventually
    (A.ewA _ hK)] with k hk
  exact hbound (G.subsequence k) t (Ioo_subset_Icc_self ht) x hx (hk hx)
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.byP
open aaI
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S)
theorem itj (x : cZ) :
    Tendsto (fun t => (F.flow.metric t).jd x)
      (𝓝[<] S) (𝓝 (L.coefficients x)) := by
  let e := (continuousMultilinearCurryFin0 ℝ cZ (aaT 3))
  have h := e.continuous.continuousAt.tendsto.comp (L.pw6 0 x)
  convert! h using 1
theorem dc7 (x u v : cZ) :
    Tendsto (fun t => (F.flow.metric t).inner x u v)
      (𝓝[<] S) (𝓝 (L.coefficients x u v)) := by
  have hc : Continuous (fun A : aaT 3 => A u v) := by fun_prop
  exact hc.continuousAt.tendsto.comp (L.itj x)
theorem itk (x u v : cZ) :
    L.coefficients x u v = L.coefficients x v u := by
  apply tendsto_nhds_unique (L.dc7 x u v)
  apply (L.dc7 x v u).congr'
  exact Eventually.of_forall (fun t => (F.flow.metric t).symm _ _ _)
variable (P : kD.{0}) (E0 : aHV g0)
  {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
include P hS hSF hB kL
theorem dqc (x v : cZ) :
    Real.exp (-6 * B * S) * g0.metric.inner x v v ≤ L.coefficients x v v ∧
      L.coefficients x v v ≤ Real.exp (6 * B * S) * g0.metric.inner x v v := by
  have hm : Qm (fun t : ℝ => Real.exp (-6 * B * t) * g0.metric.inner x v v) := by
    fun_prop
  have hp : Qm (fun t : ℝ => Real.exp (6 * B * t) * g0.metric.inner x v v) := by
    fun_prop
  have hb : ∀ᶠ t in 𝓝[<] S,
      Real.exp (-6 * B * t) * g0.metric.inner x v v ≤ (F.flow.metric t).inner x v v ∧
        (F.flow.metric t).inner x v v ≤ Real.exp (6 * B * t) * g0.metric.inner x v v := by
    filter_upwards [Ico_mem_nhdsLT hS] with t ht
    exact iss F P ⟨ht.1, ht.2.trans_le hSF⟩ hB.le
      (fun s hs y => kL s ⟨hs.1, hs.2.trans_lt ht.2⟩ y) x v
  exact ⟨le_of_tendsto_of_tendsto
      (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (L.dc7 x v v) (hb.mono fun _ ht => ht.1),
    le_of_tendsto_of_tendsto (L.dc7 x v v)
      (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hb.mono fun _ ht => ht.2)⟩
theorem itl (x v : cZ) (hv : v ≠ 0) :
    0 < L.coefficients x v v :=
  (mul_pos (Real.exp_pos _) (g0.metric.pos x v hv)).trans_le
    (L.dqc P hS hSF hB kL x v).1
noncomputable def metric : RiemannianMetric 3 cZ :=
  RiemannianMetric.cyF L.coefficients
    (L.pw4 P E0 hS hSF hB kL) L.itk
    (L.itl P hS hSF hB kL)
theorem dnv :
    (L.metric P E0 hS hSF hB kL).jd = L.coefficients := rfl
theorem w0Z (x v : cZ) :
    g0.metric.cV x v ≤
      Real.exp (3 * B * S) * (L.metric P E0 hS hSF hB kL).cV x v := by
  have h := mul_le_mul_of_nonneg_left
    (L.dqc P hS hSF hB kL x v).1 (Real.exp_nonneg (6 * B * S))
  have hcancel : Real.exp (6 * B * S) * Real.exp (-6 * B * S) = 1 := by
    rw [← Real.exp_add, show 6 * B * S + -6 * B * S = 0 by ring, Real.exp_zero]
  have d7 : g0.metric.inner x v v ≤
      Real.exp (6 * B * S) * (L.metric P E0 hS hSF hB kL).inner x v v := by
    change g0.metric.inner x v v ≤ Real.exp (6 * B * S) * L.coefficients x v v
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hexp : Real.exp (6 * B * S) = Real.exp (3 * B * S) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have yT := Real.sqrt_le_sqrt d7
  rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at yT
  exact yT
theorem wZQ : mC (L.metric P E0 hS hSF hB kL) :=
  RiemannianMetric.jPT
    g0.metric (L.metric P E0 hS hSF hB kL) 0 g0.complete (Real.exp_pos _)
    (L.w0Z P E0 hS hSF hB kL)
end PoincareMT.nD.byP
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wQu
    (n : ℕ) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ lambda C : ℝ, 0 < lambda ∧ 1 ≤ C ∧
      ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
        letI := hNE
        letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
        letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
        ∀ (g : RiemannianMetric n U) (_D : aO g) (p : U) (x : V n), x ∈ U →
          let B := g.c7 (extChartAt (𝓡 n) p).symm
          (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B x‖ ≤ M) →
          (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
          let A := fun i j => EuclideanSpace.proj i ((B x).inverse (EuclideanSpace.proj j))
          (∀ i j : Fin n, |A i j| ≤ C) ∧
          (∀ z : Fin n → ℝ, lambda * (∑ i, z i ^ 2) ≤
            ∑ i, ∑ j, A i j * z i * z j) := by
  obtain ⟨C, hC, hbound⟩ := lNU n ha M
  have hB : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a / (max 1 M) ^ 2, C, div_pos ha (sq_pos_of_pos hB), hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx B hj he A
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hb := hbound U hU hNE g D p x hx hj he
  have hi : ‖(bXM U hU g D p x).1.1‖ ≤ C :=
    (norm_fst_le _).trans ((norm_fst_le _).trans hb)
  have hG : ‖B x‖ ≤ max 1 M := by
    apply le_trans _ (le_max_right _ _)
    simpa only [norm_iteratedFDeriv_zero] using hj 0 (by omega)
  have hxt : x ∈ (extChartAt (𝓡 n) p).target := by
    rw [gFO (𝕜 := ℝ) hU p]
    exact hx
  constructor
  · intro i j
    have hi' := (pi_norm_le_iff_of_nonneg hC0).mp hi i
    have hij := (pi_norm_le_iff_of_nonneg hC0).mp hi' j
    change ‖A i j‖ ≤ C at hij
    simpa only [Real.norm_eq_abs] using hij
  · intro z
    exact ContinuousLinearMap.wSF (B x)
      (g.aDh p hxt) ha.le hB hG he (WithLp.toLp 2 z)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.fVq
open aaI aaI.Bootstrap
variable {S τ : ℝ}
  (G : bY 3 cZ (Icc 0 S))
  (H : bY 3 cZ (Ico 0 τ))
noncomputable def coefficients (p : ℝ × cZ) : aaT 3 :=
  if p.1 < S then (G.metric p.1).jd p.2
  else (H.metric (p.1 - S)).jd p.2
theorem jPu {t : ℝ} (ht : t < S) (x : cZ) :
    coefficients G H (t, x) = (G.metric t).jd x := by
  simp only [coefficients, ht, if_true]
theorem lNZ {t : ℝ} (ht : S ≤ t) (x : cZ) :
    coefficients G H (t, x) = (H.metric (t - S)).jd x := by
  simp only [coefficients, not_lt.mpr ht, if_false]
theorem puS (m : ℕ) {t : ℝ} (ht : t < S) (x : cZ) :
    ah6 m (coefficients G H) (t, x) = ah6 m
      (fun p : ℝ × cZ => (G.metric p.1).jd p.2) (t, x) := by
  funext j
  simp only [ah6, jPu G H ht]
theorem puT (m : ℕ) {t : ℝ} (ht : S ≤ t) (x : cZ) :
    ah6 m (coefficients G H) (t, x) = ah6 m
      (fun p : ℝ × cZ => (H.metric p.1).jd p.2)
      (t - S, x) := by
  funext j
  simp only [ah6, lNZ G H ht]
theorem puU :
    Qp ℝ ∞ (fun p : ℝ × cZ =>
      (G.metric p.1).jd p.2) (Ioc 0 S ×ˢ univ) :=
  G.jPv.mono (prod_mono Ioc_subset_Icc_self (Subset.refl univ))
theorem puV :
    Qp ℝ ∞ (fun p : ℝ × cZ =>
      (H.metric (p.1 - S)).jd p.2) (Ico S (S + τ) ×ˢ univ) := by
  have abf : Qo ℝ ∞ (fun p : ℝ × cZ => (p.1 - S, p.2)) := by
    fun_prop
  apply H.jPv.comp abf.contDiffOn
  intro p hp
  exact ⟨⟨sub_nonneg.mpr hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
theorem puW :
    Qp ℝ ∞ (coefficients G H) ((Ioo 0 (S + τ) \ {S}) ×ˢ univ) :=
  wUC (puU G) (puV H)
theorem puX (oC : H.metric 0 = G.metric S) (m : ℕ) :
    ContinuousOn (fun p : ℝ × cZ =>
      iteratedFDeriv ℝ m (fun x => coefficients G H (p.1, x)) p.2)
      (Ioo 0 (S + τ) ×ˢ univ) := by
  apply wUD
    (puU G) (puV H)
  intro x
  simp only [sub_self, oC]
theorem dp4 (t : ℝ) (x : cZ) :
    ah6 2 (coefficients G H) (t, x) ∈ boI 3 := by
  by_cases ht : t < S
  · rw [puS G H 2 ht]
    exact G.ptp t x
  · rw [puT G H 2 (not_lt.mp ht)]
    exact H.ptp (t - S) x
variable (hS : 0 < S) (hτ : 0 < τ)
include hS hτ
set_option synthInstance.maxHeartbeats 400000 in
theorem puY {t : ℝ}
    (ht : t ∈ Ioo 0 (S + τ)) (hne : t ≠ S) (x : cZ) :
    deriv (fun s => coefficients G H (s, x)) t =
      a0J 3 (ah6 2 (coefficients G H) (t, x)) := by
  have hnS : (Ioo 0 S).Nontrivial := by
    refine ⟨S / 3, ⟨?_, ?_⟩, 2 * S / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hnτ : (Ioo 0 τ).Nontrivial := by
    refine ⟨τ / 3, ⟨?_, ?_⟩, 2 * τ / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  by_cases htS : t < S
  · let G' := Poincare.Geometry.bY.ad8.asr G
      Ioo_subset_Icc_self ordConnected_Ioo hnS
    have hd := G'.pto isOpen_Ioo ⟨ht.1, htS⟩ x
    have heq : (fun s => coefficients G H (s, x)) =ᶠ[𝓝 t]
        (fun s => (G.metric s).jd x) := by
      filter_upwards [Iio_mem_nhds htS] with s hs
      exact jPu G H hs x
    rw [heq.deriv_eq, puS G H 2 htS]
    exact hd.deriv
  · have hSt : S < t := lt_of_le_of_ne (not_lt.mp htS) (Ne.symm hne)
    let H' := Poincare.Geometry.bY.ad8.asr H
      Ioo_subset_Ico_self ordConnected_Ioo hnτ
    have htime : t - S ∈ Ioo 0 τ := ⟨sub_pos.mpr hSt, by linarith [ht.2]⟩
    have hd := H'.pto isOpen_Ioo htime x
    have abf : Qq (fun s : ℝ => s - S) 1 t := (hasDerivAt_id t).sub_const S
    have hc := hd.scomp t abf
    have heq : (fun s => coefficients G H (s, x)) =ᶠ[𝓝 t]
        (fun s => (H.metric (s - S)).jd x) := by
      filter_upwards [Ioi_mem_nhds hSt] with s hs
      exact lNZ G H hs.le x
    rw [heq.deriv_eq, puT G H 2 hSt.le]
    have h := hc.deriv
    simp only [one_smul] at h
    convert! h using 1
set_option synthInstance.maxHeartbeats 400000 in
theorem wQ4 (oC : H.metric 0 = G.metric S) :
    Qp ℝ ∞ (coefficients G H) (Ioo 0 (S + τ) ×ˢ univ) :=
  wRb
    (bAv 3) (bIO 3)
    (puW G H) (puX G H oC)
    (fun p _ => dp4 G H p.1 p.2)
    (fun p hp => puY G H hS hτ hp.1.1 hp.1.2 p.2)
set_option synthInstance.maxHeartbeats 400000 in
theorem wQ5 (oC : H.metric 0 = G.metric S)
    {t : ℝ} (ht : t ∈ Ioo 0 (S + τ)) (x : cZ) :
    Qq (fun s => coefficients G H (s, x))
      (a0J 3 (ah6 2 (coefficients G H) (t, x))) t :=
  wRc
    (p := (t, x))
    (bAv 3) (bIO 3)
    (puW G H) (puX G H oC)
    (fun p _ => dp4 G H p.1 p.2)
    (fun p hp => puY G H hS hτ hp.1.1 hp.1.2 p.2)
    ⟨ht, mem_univ x⟩
end PoincareMT.nD.fVq
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def jPA (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 4) : ℝ :=
  irU n J + 2 * irT
    (aEy n (aR2 2 2 J))
theorem ptF (n : ℕ) :
    ContinuousOn (jPA n) (bTS n 2) := by
  intro J hJ
  apply ContinuousAt.continuousWithinAt
  have hL := (wRw n).continuousAt
    ((dEk n 2).mem_nhds hJ)
  have hK : ContinuousAt (fun A => aEy n (aR2 2 2 A)) J :=
    ((aEy n).comp (aR2 2 2)).continuous.continuousAt
  have hR : ContinuousAt
      (fun A : Jet (Qa ℝ (Fin n)) (aaT n) 4 =>
        irT (aEy n (aR2 2 2 A))) J :=
    (wRt
      (J := aEy n (aR2 2 2 J)) hJ).comp_of_eq hK rfl
  exact hL.add (hR.const_mul 2)
theorem lN5 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    jPA n (ah6 4
      (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)) =
      D.laplacian D.aF x + 2 * D.z6 x := by
  have hK := congrArg (aEy n) (dAb 2 2
    (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x))
  rw [aRi] at hK
  simp only [jPA, wRx D, hK,
    wRu D]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
noncomputable def bMz :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g) (_p : U), V n → Raw n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x
  exact (bXM U hU g D p x).2.1
noncomputable def dUa :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g) (_p : U) (_x : V n), bdU n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x d l j k m
  exact fderiv ℝ (fun y => bMz U hU g D p y l j k m) x
    (EuclideanSpace.single d 1) +
      b2i (bXM U hU g D p x).1.2 d
        (bMz U hU g D p x) l j k m
noncomputable def irJ :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g) (_p : U) (_x : V n), bdU n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x i l j k m
  exact ∑ d : Fin n, EuclideanSpace.proj i
    ((g.c7 (extChartAt (𝓡 n) p).symm x).inverse (EuclideanSpace.proj d)) *
      dUa U hU g D p x d l j k m
theorem jPl :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      DifferentiableAt ℝ (bMz U hU g D p) x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  obtain ⟨gE, DE, W, hW, hxW, _hWU, _hcoeff, _hconn, kq⟩ :=
    ps8 U hU g D p x hx
  apply (ps9 DE x).differentiableAt.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hxW] with y hy
  funext l j k m
  change EuclideanSpace.proj l (D.curvature ((extChartAt (𝓡 n) p).symm y)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)) = _
  rw [kq y hy]
theorem wQE :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      ∀ (l j k m : Fin n) (v : V n),
        fderiv ℝ (fun y => bMz U hU g D p y l j k m) x v =
          (bXM U hU g D p x).2.2 v l j k m := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx l j k m v
  let L0 : Raw n →L[ℝ] (Fin n → Fin n → Fin n → ℝ) := ContinuousLinearMap.proj l
  let L1 : (Fin n → Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
    ContinuousLinearMap.proj j
  let L2 : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.proj k
  let L3 : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj m
  let L : Raw n →L[ℝ] ℝ := L3.comp (L2.comp (L1.comp L0))
  have hd := L.hasFDerivAt.comp x
    (jPl U hU g D p x hx).hasFDerivAt
  exact congrArg (fun A => A v) hd.fderiv
theorem flP :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (p : U) (x : V n),
      ebv n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          (g.c7 (extChartAt (𝓡 n) p).symm x).inverse := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g p x
  simp only [ebv, jPm, aRi]
  rfl
theorem lNF :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      fVk n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          (bXM U hU g D p x).1.2 := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  exact congrArg (fun B => B.1.2)
    (lNJ U hU g D p x hx)
theorem lNG :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      fVl n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          bMz U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  exact congrArg (fun B => B.2.1)
    (lNJ U hU g D p x hx)
theorem jPi :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      fVm n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          dUa U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  have hb := lNJ U hU g D p x hx
  have hg := congrArg (fun B => B.1.2) hb
  have hR := congrArg (fun B => B.2.1) hb
  have hd := congrArg (fun B => B.2.2) hb
  funext d l j k m
  dsimp only [fVm, fVk, fVl,
    dUa]
  rw [show bdv 2 (ewn n) (ah6 3
    (fun z : ℝ × V n => g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
      (bXM U hU g D p x).2.2 from hd]
  rw [wQE U hU g D p x hx]
  dsimp only [gFB] at hg hR
  rw [hg, hR]
  rfl
theorem wQs :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      jPn n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          irJ U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  funext i l j k m
  dsimp only [jPn, irJ]
  rw [flP U hU,
    jPi U hU g D p x hx]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
open aaI aaI.Bootstrap
noncomputable def lNE {n : ℕ}
    (J0 J1 : Jet (V n) (aaT n) 3) (H : FH n) (A : FA n) (S : FS n) : bdU n :=
  ewl (ebv n J0) (ebv n J1)
    (fVk n J0) (fVl n J1)
      (fVm n J1) H A S
noncomputable def lNH {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    (J0 J1 : Jet (V n) (aaT n) 3)
    (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) : Fin dS → ℝ :=
  eTV qS (ebv n J0) (ebv n J1)
    (fVk n J0) (fVl n J1)
      (fVm n J1) (jPn n J1) d H A S
theorem wQS
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ CF CW : ℝ, 0 ≤ CF ∧ 0 ≤ CW ∧
      ∀ J0 J1 : Jet (V n) (aaT n) 3,
        ‖J0‖ ≤ M → ‖J1‖ ≤ M →
        (∀ v, a * ‖v‖ ^ 2 ≤
          (continuousMultilinearCurryFin0 ℝ (V n) (aaT n) (J0 0)) v v) →
        (∀ v, a * ‖v‖ ^ 2 ≤
          (continuousMultilinearCurryFin0 ℝ (V n) (aaT n) (J1 0)) v v) →
        (∀ (H : FH n) (A : FA n) (S : FS n),
          (∑ alpha : Fin dS, ∑ i : Fin n,
            cbW qS (lNE J0 J1 H A S i) alpha ^ 2) ≤
            CF * ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2))) ∧
        (∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) (ε : ℝ), 0 < ε →
          (∑ alpha : Fin dS, 2 * qS S alpha *
            lNH qS J0 J1 d H A S alpha) ≤
            ε * (∑ beta, d beta ^ 2) + (CW / ε + CW) *
              ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2))) := by
  obtain ⟨K, hK, hKU, agg⟩ := da7 n 1 ha M
  have hf : ContinuousOn
      (Prod.fst : Jet (V n) (aaT n) 3 × Jet (V n) (aaT n) 3 →
        Jet (V n) (aaT n) 3) (K ×ˢ K) := continuous_fst.continuousOn
  have hs : ContinuousOn
      (Prod.snd : Jet (V n) (aaT n) 3 × Jet (V n) (aaT n) 3 →
        Jet (V n) (aaT n) 3) (K ×ˢ K) := continuous_snd.continuousOn
  have hI0 := (gFE n).continuousOn.comp hf
    (fun _ hp => hKU hp.1)
  have hI1 := (gFE n).continuousOn.comp hs
    (fun _ hp => hKU hp.2)
  have hg := (lNN n).comp hf (fun _ hp => hKU hp.1)
  have hR := (lNO n).comp hs (fun _ hp => hKU hp.2)
  have hk := (lNP n).comp hs (fun _ hp => hKU hp.2)
  have hv := (wQR n).comp hs (fun _ hp => hKU hp.2)
  have hgc (i j l : Fin n) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hg i) j) l
  have hRc (l j k m : Fin n) := continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (continuousOn_pi.mp hR l) j) k) m
  have hkc (d l j k m : Fin n) := continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hk d) l) j) k) m
  have hvc (i l j k m : Fin n) := continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hv i) l) j) k) m
  obtain ⟨CF, hCF, aqc⟩ := wQQ
    (hK.prod hK) qH qA qS hI0 hI1 hgc hRc hkc
  obtain ⟨CW, hCW, awd⟩ := wQT
    (hK.prod hK) qH qA qS hI0 hI1 hgc hRc hkc hvc
  refine ⟨CF, CW, hCF, hCW, fun J0 J1 h0 h1 he0 he1 => ?_⟩
  have hp : (J0, J1) ∈ K ×ˢ K := ⟨agg J0 h0 he0, agg J1 h1 he1⟩
  exact ⟨aqc (J0, J1) hp, awd (J0, J1) hp⟩
end PoincareMT.nD.aDt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
  (P : byI)
  (R : asF F.flow.metric (aST F))
local notation "G" => aza
  (I := aST F) (F := F.flow) R
include P
theorem wOy (Good : (G).point → Prop)
    (hbad : ∀ Q : ℝ, 0 < Q → ∃ p : (G).point, Q ≤ (G).scalar p ∧ ¬ Good p) :
    ∃ p : ℕ → (G).point,
      (∀ k : ℕ, (k : ℝ) + 1 < (G).scalar (p k) ∧ ¬ Good (p k) ∧
        ∀ q : (G).point, q.1 ≤ (p k).1 → 4 * (G).scalar (p k) ≤ (G).scalar q → Good q) ∧
      Tendsto (fun k => (G).scalar (p k)) atTop atTop := by
  classical
  have hchoose (k : ℕ) : ∃ p : (G).point,
      (k : ℝ) + 1 < (G).scalar p ∧ ¬ Good p ∧
        ∀ q : (G).point, q.1 ≤ p.1 → 4 * (G).scalar p ≤ (G).scalar q → Good q := by
    obtain ⟨p0, aqD, wOz⟩ := hbad (2 * ((k : ℝ) + 1) + 1) (by positivity)
    obtain ⟨B, hB⟩ := prP F P R
      (bPX R p0)
    have hbounded : BddAbove ((G).scalar '' {p : (G).point | p.1 ≤ p0.1 ∧ ¬ Good p}) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact hB q hq.1
    have hpos : 0 < (G).scalar p0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    obtain ⟨p, _, hp, hvalue, adX⟩ := wOA
      (fun p : (G).point => p.1) (G).scalar Good p0 wOz hpos hbounded
    have bGc : (k : ℝ) + 1 < (G).scalar p := by linarith
    refine ⟨p, bGc, hp, ?_⟩
    intro q htime tW
    apply adX q htime
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  choose p hp using hchoose
  refine ⟨p, hp, ?_⟩
  apply tendsto_atTop_mono (g := fun k : ℕ => (G).scalar (p k))
    (f := fun k : ℕ => (k : ℝ)) _ tendsto_natCast_atTop_atTop
  intro k
  linarith [(hp k).1]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
  (P : byI)
  (R : asF F.flow.metric (aST F))
local notation "G" => aza
  (I := aST F) (F := F.flow) R
include P
theorem wPH (p : ℕ → (G).point)
    (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
    {mu : ℝ} (hmu : 0 ≤ mu) :
    irz
      (bo4 (G) p mo aG4) mu := by
  let S := bo4 (G) p mo aG4
  have htime := prR F P R p aG4
  intro _ _
  filter_upwards [htime.eventually_ge_atTop mu] with k hk
  intro x _
  let d := irA S k x mu
  have hQ : 0 < S.scale k := mo k
  have hm : 0 < max (S.scale k) ((G).scalar ⟨(p k).1, x⟩) :=
    hQ.trans_le (le_max_left _ _)
  have hd : d ≤ mu := by
    apply (div_le_iff₀ hm).mpr
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hmu
  refine ⟨wOb (I := aST F) (F := F.flow)
    R ⟨(p k).1, x⟩ (S.scale k) d hQ ?_⟩
  intro s hs
  have lB : (p k).1 ∈ Ico 0 F.lifetime := bPX R (p k)
  constructor
  · have nW : -(p k).1 ≤ s / S.scale k := by
      apply (le_div_iff₀ hQ).mpr
      change mu ≤ S.scale k * (p k).1 at hk
      nlinarith [hs.1]
    linarith
  · exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le)).trans_lt lB.2
end PoincareMT.nD
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem wNL
    (D : aO (dEl 2 (by norm_num))) :
    D.aF 0 = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i j : Fin 3) : (b i) j = if i = j then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have acN : Matrix.of (fun i j => btP 2 0 (b i) (b j)) =
        Matrix.diagonal ![2, 2, 1] := by
    ext i j
    change btP 2 0 (b i) (b j) = _
    rw [ewc]
    simp only [hb]
    fin_cases i <;> fin_cases j <;>
      norm_num [cno, bTR,
        Matrix.diagonal, Fin.ext_iff]
  have asQ (i j : Fin 3) : D.e4 0 (b i) (b j) =
      Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ) i j := by
    rw [prM (by norm_num) D]
    simp only [hb]
    fin_cases i <;> fin_cases j <;>
      norm_num [cno, bTR,
        Matrix.diagonal, Fin.ext_iff]
  have hscalar : D.aF 0 = ∑ i : Fin 3, ∑ j : Fin 3,
      (Matrix.of (fun i j => btP 2 0 (b i) (b j)))⁻¹ i j *
        D.e4 0 (b i) (b j) := by
    convert! (PoincareMT.aO.brh.cSF D) 0 b using 1
  have hi : (Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ))⁻¹ =
      Matrix.diagonal ![1 / 2, 1 / 2, 1] := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Fin.ext_iff]
  rw [hscalar, acN, hi]
  simp only [asQ]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul]
  norm_num [Fin.sum_univ_three,
    show (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl]
theorem wNM {eta : ℝ} (jh : 0 < eta) :
    ∃ zeta : ℝ, 0 < zeta ∧ ∀ (g : RiemannianMetric 3 E₃) (D : aO g),
      (∀ j ≤ 2, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        g.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) -
          btP 2 y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0‖ ≤ zeta) →
        |D.aF 0 - 1| < eta := by
  let g₀ := dEl 2 (by norm_num)
  let D₀ := g₀.a6k
  obtain ⟨zeta, axi, hbound⟩ := prN D₀ 0 jh
  refine ⟨zeta, axi, ?_⟩
  intro g D hb
  have h := hbound g D hb
  rwa [wNL D₀] at h
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afa9 :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afba :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbb :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbc :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem eTK (t : ℝ) :
    apG t 0 = (2 * (1 - t)) • aTI +
      ahr.smulRight ahr := by
  rw [apG, gER]
  module
theorem iqT {t : ℝ} (ht : t < 1) :
    (bv9 t).1.IsInvertible := by
  have ha : 0 < min (2 * (1 - t)) 1 := lt_min (by linarith) zero_lt_one
  apply aF4.bu6 ha
  intro v
  have hsplit := congrArg (fun A : aaT 3 => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have hV : 0 ≤ ahr v * ahr v := mul_self_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (2 * (1 - t)) 1) hH
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (2 * (1 - t)) 1) hV
  change min (2 * (1 - t)) 1 * ‖v‖ ^ 2 ≤ apG t 0 v v
  rw [eTK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [← hsplit, mul_add]
  exact add_le_add h1 (by simpa only [one_mul] using h2)
theorem wJ2 (t : ℝ) (u v : E) :
    aKk (bv9 t) u v = 0 := by
  simp [aKk, bv9, aax,
    gE8, gEQ, asL]
theorem jOg (t : ℝ) (u w v z : E) :
    aY3 (bv9 t) u w v z =
      2 * (1 - t) * (aTI u v * aTI w z -
        aTI u z * aTI w v) := by
  unfold aY3
  simp only [wJ2]
  simp only [bv9, aax,
    lMj, gE8,
    gEQ, zero_apply, map_zero, neg_zero, add_zero,
    sub_zero, smul_apply, smul_zero, smul_eq_mul, lLE]
  ring
theorem wJ3 {t : ℝ} (ht : t < 1) (i : Fin 3) :
    (bv9 t).1.inverse (EuclideanSpace.proj i) =
      cnn t i • e i := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have heq : (bv9 t).1
      (cnn t i • e i) = EuclideanSpace.proj i := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    change apG t 0 (cnn t i • e i) (e j) = _
    rw [eTK]
    simp only [map_smul, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, dcP, bXy]
    fin_cases i <;> fin_cases j <;>
      simp [cnn, byM,
        oK,
        EuclideanSpace.inner_single_left, PiLp.proj_apply, htime, mul_assoc]
  rw [← heq, (iqT ht).inverse_apply_self]
theorem pqi {t : ℝ} (ht : t < 1) :
    aFc (bv9 t) = (1 - t)⁻¹ := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  unfold aFc byo
  simp only [wJ3 ht,
    jOg, dcP]
  simp [Fin.sum_univ_succ, cnn, byM,
    oK,
    EuclideanSpace.inner_single_left, PiLp.proj_apply]
  field_simp [htime]
  ring
theorem wJ4 (t : ℝ) :
    bAU (e 0) (e 2) (bv9 t) = 2 * (1 - t) := by
  unfold bAU
  change apG t 0 (e 0) (e 0) *
      apG t 0 (e 2) (e 2) -
        (apG t 0 (e 0) (e 2)) ^ 2 = _
  rw [eTK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    dcP, bXy]
  simp [byM, oK]
theorem wJ5 {C t : ℝ} (hC : 0 < C) (ht : t < 1) :
    bv9 t ∈ bk6 C (e 0) (e 2) := by
  refine ⟨iqT ht, ?_, ?_⟩
  · rw [wJ4]
    positivity
  · unfold gE4
    rw [pqi ht, jOg]
    have hzero : aTI (e 2) (e 2) = 0 := by
      rw [dcP]
      simp [byM, oK]
    have aIE : aTI (e 0) (e 2) = 0 := by
      rw [dcP]
      simp [byM, oK]
    rw [hzero, aIE, mul_zero, zero_mul, sub_self, mul_zero, zero_div, sub_zero]
    exact mul_pos (inv_pos.mpr hC) (inv_pos.mpr (sub_pos.mpr ht))
theorem wJL {C theta : ℝ}
    (hC : 0 < C) (lX : theta < 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc (0 : ℝ) theta, ∀ J : afh 3,
      ‖J - bv9 t‖ ≤ delta → J ∈ bk6 C (e 0) (e 2) := by
  obtain ⟨delta, hdelta, aby⟩ := jOx C (e 0) (e 2)
    (isCompact_Icc.image lLN)
    (by
      rintro J ⟨t, ht, rfl⟩
      exact wJ5 hC (ht.2.trans_lt lX))
  exact ⟨delta, hdelta, fun t ht J iJ => aby _ ⟨t, ht, rfl⟩ J iJ⟩
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable local instance afbJ :
    Qd (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbK :
    Qk ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem jNR (g₀ : k5)
    {K : Set E} (hK : Qj K) (m : ℕ) :
    ∃ delta a Z : ℝ, 0 < delta ∧ 0 < a ∧ 1 ≤ Z ∧
      ∀ (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
        (tip : S.carrier) (scale eta : ℝ) (Q : azy g₀ S g tip scale eta),
      eta ≤ delta → K ⊆ g₀.metric.ball 0 eta⁻¹ ∧
        ∀ x ∈ K, (∀ v : E, a * ‖v‖ ^ 2 ≤ Q.a0U x v v) ∧
          ∀ j ≤ m, ‖iteratedFDeriv ℝ j Q.a0U x‖ ≤ Z := by
  classical
  obtain ⟨delta, hdelta, hdomain⟩ := flw g₀ hK m
  obtain ⟨a, ha, jG⟩ := azy.pqp g₀ hK
  obtain ⟨B, hB, oq⟩ := M36.eSA hK
    (fun x _ => g₀.metric.afL x) m
  choose C hC yJ using fun j : Fin (m + 1) =>
    azy.jOv.{u} g₀ hK j.val
  let Z := B + ∑ j : Fin (m + 1), C j
  have hsum : 0 ≤ ∑ j : Fin (m + 1), C j :=
    Finset.sum_nonneg (fun j _ => (hC j).le)
  refine ⟨min delta (1 / 2), a, Z, lt_min hdelta (by norm_num), ha,
    hB.trans (le_add_of_nonneg_right hsum), ?_⟩
  intro S g tip scale eta Q cQ
  obtain ⟨horder, hsub⟩ := hdomain eta Q.aIP (cQ.trans (min_le_left _ _))
  have kF : eta ≤ 1 / 2 := cQ.trans (min_le_right _ _)
  refine ⟨hsub, ?_⟩
  intro x hx
  refine ⟨jG S g tip scale eta Q kF hsub x hx, ?_⟩
  intro j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hnorm := yJ i S g tip scale eta Q (hj.trans horder) hsub x hx
  have hQ := Q.flx.contDiffAt
    (Q.toPartialDiffeomorph.open_source.mem_nhds (hsub hx))
  have hg := g₀.metric.afL x
  rw [iteratedFDeriv_sub_apply
    (hQ.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))] at hnorm
  calc
    _ ≤ ‖iteratedFDeriv ℝ j Q.a0U x -
          iteratedFDeriv ℝ j g₀.metric.jd x‖ +
        ‖iteratedFDeriv ℝ j g₀.metric.jd x‖ := norm_le_norm_sub_add _ _
    _ ≤ C i * eta + B := add_le_add hnorm (oq j hj x hx)
    _ ≤ C i + B := add_le_add
      (mul_le_of_le_one_right (hC i).le (by linarith only [kF])) le_rfl
    _ ≤ Z := by
      have hi := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ i)
      dsimp [Z]
      linarith only [hi]
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbN :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbO :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbP :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbQ :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem lLR (g0 : k5)
    {K : Set E} (hK : Qj K) {accuracy : ℝ} (aHs : 0 < accuracy) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
        (tip : S.carrier) (scale eta : ℝ) (Q : azy g0 S g tip scale eta),
      eta ≤ delta → K ⊆ g0.metric.ball 0 eta⁻¹ ∧
        ∀ x ∈ K, ‖aax Q.a0U x -
          aax g0.metric.jd x‖ ≤ accuracy := by
  classical
  obtain ⟨d, hd, hdomain⟩ := flw g0 hK 2
  choose C hC hbound using fun j : Fin 3 =>
    azy.jOv.{u} g0 hK j.val
  let B := ∑ j : Fin 3, C j
  have hB : 0 < B := Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty
  refine ⟨min d (accuracy / B), lt_min hd (div_pos aHs hB), ?_⟩
  intro S g tip scale eta Q cQ
  obtain ⟨horder, hsub⟩ := hdomain eta Q.aIP (cQ.trans (min_le_left _ _))
  refine ⟨hsub, ?_⟩
  intro x hx
  apply flf
  intro j hj
  let i : Fin 3 := ⟨j, by omega⟩
  have h := hbound i S g tip scale eta Q (hj.trans horder) hsub x hx
  have hQ := Q.flx.contDiffAt
    (Q.toPartialDiffeomorph.open_source.mem_nhds (hsub hx))
  have hg := g0.metric.afL x
  rw [iteratedFDeriv_sub_apply
    (hQ.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))] at h
  have hCB : C i ≤ B := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ i)
  have aEn : B * eta ≤ accuracy := by
    have hh := (le_div_iff₀ hB).mp (cQ.trans (min_le_right _ _))
    simpa only [mul_comm] using hh
  exact h.trans ((mul_le_mul_of_nonneg_right hCB Q.aIP.le).trans aEn)
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open M36
local notation "E" => cZ
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afaz : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaA : Qk ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem jOs
    (g : RiemannianMetric 3 E) (D : aO g)
    {B C : r6 3 E 2} {x : E}
    (h : ∀ᶠ y in nhds x, B y = C y) (m : ℕ) :
    aYV g D B m x =
      aYV g D C m x := by
  have hdiff : ∀ᶠ y in nhds x,
      (fun v => B y v - g.inner y (v 0) (v 1)) =
        (fun v => C y v - g.inner y (v 0) (v 1)) := by
    filter_upwards [h] with y hy
    rw [hy]
  unfold aYV
  apply Finset.sum_congr rfl
  intro j _
  have hderiv :=
    (eTz D hdiff j).self_of_nhds
  unfold RiemannianMetric.acp
  rw [hderiv]
theorem wJn
    {F : kW.{u}} (S : anL F.n5)
    {t A eta : ℝ} {I : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : E → (F.slice t).carrier) {W : Set E} (hW : IsOpen W)
    (hAW : F.n5.metric.ball 0 A ⊆ W)
    (B : ℝ × E → V) (bound : ℝ) (hbound : bound < eta ^ 2)
    (bMt : S.base.lifetime = 1)
    (htime : ∀ s ∈ I, s ∈ Ico 0 S.base.lifetime)
    (himage : chart '' F.n5.metric.ball 0 A = U)
    (yA : ∀ s (hs : s ∈ I), ∀ y ∈ W, ∀ v w : E,
      B (s, y) v w = e.abL s hs (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y w))
    (yJ : ∀ s ∈ I, ∀ x ∈ F.n5.metric.ball 0 A,
      aYV (S.metric s) (S.connection s)
        (fun y v => B (s, y) (v 0) (v 1)) ⌊eta⁻¹⌋₊ x ≤ bound) :
    atT F S A eta e chart := by
  refine ⟨bound, hbound, bMt, htime, himage, ?_⟩
  intro s hs x hx
  have heq : (fun y (v : Fin 2 → E) => B (s, y) (v 0) (v 1)) =ᶠ[nhds x]
      (fun y v => e.abL s hs (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) chart y (v 1))) := by
    filter_upwards [hW.mem_nhds (hAW hx)] with y hy
    funext v
    exact yA s hs y hy (v 0) (v 1)
  exact (jOs (S.metric s) (S.connection s)
    (x := x) heq ⌊eta⁻¹⌋₊).symm.trans_le (yJ s hs x hx)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace PoincareMT.rH
local notation "E" => cZ
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afan : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afao : Qk ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem wJd
    {X Y : Type*} [PseudoMetricSpace Y] {f : ℕ → X → Y} {g : X → Y} {K : Set X}
    (hsub : ∀ sigma : ℕ → ℕ, StrictMono sigma →
      ∃ tau : ℕ → ℕ, StrictMono tau ∧
        Qb (fun n => f (sigma (tau n))) g atTop K) :
    Qb f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  by_contra hnot
  obtain ⟨sigma, oO, hbad⟩ :=
    extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨tau, _, hconv⟩ := hsub sigma oO
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv epsilon hepsilon).exists
  exact hbad (tau n) hn
theorem wJe
    {g0 : k5} {E0 : agj g0}
    (U : cuK g0 E0)
    (G : ao0 g0) (S : anL g0)
    (m : ℕ)
    {f : ℕ → ℝ × cZ →
      cZ [×m]→L[ℝ] (cZ →L[ℝ] cZ →L[ℝ] ℝ)}
    {K : Set (ℝ × cZ)}
    (htime : ∀ p ∈ K, p.1 ∈ Ico (0 : ℝ) 1 ∧ p.1 < G.lifetime)
    (hconv : Qb f
      (fun p => iteratedFDeriv ℝ m (G.flow.metric p.1).jd p.2)
      atTop K) :
    Qb f
      (fun p => iteratedFDeriv ℝ m (S.metric p.1).jd p.2) atTop K := by
  apply hconv.congr_right
  intro p hp
  dsimp only
  rw [U.wJf G S (htime p hp).1 (htime p hp).2]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem gEF (jg : 0 < scale) (hc : 0 < c)
    {kQ : ℝ} (aec : kQ < origin + c / scale) :
    ∃ r ∈ Ico 0 c, origin + r / scale ∈ Ico kQ (origin + c / scale) := by
  have horigin : origin < origin + c / scale := by linarith [div_pos hc jg]
  obtain ⟨t, ht, hT⟩ := exists_between (max_lt horigin aec)
  let r := (t - origin) * scale
  have hr0 : 0 ≤ r := mul_nonneg (sub_nonneg.mpr (le_max_left origin kQ |>.trans ht.le))
    jg.le
  have lB : origin + r / scale = t := by
    dsimp [r]
    field_simp
    ring
  have hrc : r < c := by
    apply (div_lt_div_iff_of_pos_right jg).mp
    linarith
  exact ⟨r, ⟨hr0, hrc⟩, by rw [lB]; exact ⟨(le_max_right _ _).trans ht.le, hT⟩⟩
theorem wE1
    (e : rJ F C origin scale (Ico 0 c) U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hpre : Disjoint F.lG
      (Ioo (F.event (origin + c / scale) hT).kQ (origin + c / scale)))
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    (b6K : ¬ ∀ x ∈ U, ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).acu) :
    ∃ x ∈ U, ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
        ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x) ∉
            interior (F.event (origin + c / scale) hT).acu := by
  push Not at b6K
  obtain ⟨x, hx, b6K⟩ := b6K
  refine ⟨x, hx, ?_⟩
  intro s hs ht
  rw [iqi e hT hpre s hs r hr ht hr' x hx]
  exact b6K
theorem wE3
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hc : 0 < c) (hU : IsPreconnected U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (b6K : ∃ x ∈ U, ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
        ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x) ∉
            interior (F.event (origin + c / scale) hT).acu)
    (kO : ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
      ∀ i, Disjoint
        ((fun x => ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x)) '' U)
        ((F.event (origin + c / scale) hT).aaA.inverse ''
          ((F.event (origin + c / scale) hT).vP i).b9.lK)) :
    dcM F e (origin + c / scale) := by
  obtain ⟨x, hx, b6K⟩ := b6K
  apply e.wE4 hT z5 (hs0 := ⟨le_rfl, hc⟩)
  intro s hs _ ht
  exact ⟨e.pon hU hT s hs ht, kO s hs ht,
    ⟨_, mem_image_of_mem _ hx, b6K s hs ht⟩⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => cZ
local notation "V" => aaI.aaT 3
noncomputable local instance afcf : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcg : Qk ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem wMI
    {U : ℕ → Set (ℝ × E)} (hmono : Monotone U)
    {f : ℕ → ℝ × E → V} {b : ℕ → ℝ × E → V}
    (hb : ∀ i, aCh f (b i) atTop (U i)) :
    ∃ B : ℝ × E → V,
      (∀ i, EqOn B (b i) (U i)) ∧
      aCh f B atTop (⋃ i, U i) := by
  classical
  let B : ℝ × E → V := fun p =>
    if hp : p ∈ ⋃ i, U i then b (Classical.choose (mem_iUnion.mp hp)) p else 0
  have heq (i : ℕ) : EqOn B (b i) (U i) := by
    intro p hp
    have hpU : p ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i, hp⟩
    simp only [B, dif_pos hpU]
    exact wMJ
      (hb (Classical.choose (mem_iUnion.mp hpU))) (hb i)
      ⟨Classical.choose_spec (mem_iUnion.mp hpU), hp⟩
  have hcompact {K : Set (ℝ × E)} (hK : Qj K) (hKU : K ⊆ ⋃ i, U i) :
      ∃ i, K ⊆ U i :=
    hK.elim_directed_cover U (fun i => (hb i).isOpen) hKU
      (fun i j => ⟨max i j, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
  refine ⟨B, heq, ⟨isOpen_iUnion (fun i => (hb i).isOpen), ?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (((hb i).smooth.contDiffAt ((hb i).isOpen.mem_nhds hi)).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((hb i).isOpen.mem_nhds hi) (heq i))).contDiffWithinAt
  · intro K hK hKU
    obtain ⟨i, hKi⟩ := hcompact hK hKU
    exact (hb i).bMy K hK hKi
  · intro m K hK hKU
    obtain ⟨i, hKi⟩ := hcompact hK hKU
    apply ((hb i).aX1 m K hK hKi).congr_right
    intro p hp
    exact ((eventuallyEq_of_mem ((hb i).isOpen.mem_nhds (hKi hp))
      (heq i)).iteratedFDeriv ℝ m).self_of_nhds.symm
theorem wMK
    {U : ℕ → Set (ℝ × E)} (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
    (f : ℕ → ℝ × E → V)
    (hsmooth : ∀ i, ∀ᶠ k in atTop, Qp ℝ ∞ (f k) (U i))
    (hbound : ∀ i K, Qj K → K ⊆ U i → ∀ m : ℕ,
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ m (f k) p‖ ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ B : ℝ × E → V,
      aCh (fun k => f (sigma k)) B atTop (⋃ i, U i) := by
  obtain ⟨sigma, oO, b, hb⟩ := wML hU f hsmooth hbound
  obtain ⟨B, _, hB⟩ := wMI hmono hb
  exact ⟨sigma, oO, B, hB⟩
theorem wMM
    (g0 : k5) (J : Set ℝ) :
    (⋃ i : ℕ, J ×ˢ g0.metric.ball 0 ((i : ℝ) + 1)) = J ×ˢ (univ : Set E) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ⟨hi.1, mem_univ _⟩
  · intro hp
    obtain ⟨R, _, hx⟩ := prz g0 p.2
    obtain ⟨i, hi⟩ := exists_nat_gt R
    refine mem_iUnion.mpr ⟨i, hp.1, ?_⟩
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
theorem wMN
    (g0 : k5) {J : Set ℝ} (hJ : IsOpen J)
    (f : ℕ → ℝ × E → V)
    (hsmooth : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
      Qp ℝ ∞ (f k) (J ×ˢ g0.metric.ball 0 R))
    (hbound : ∀ R : ℝ, 0 < R → ∀ K : Set (ℝ × E),
      Qj K → K ⊆ J ×ˢ g0.metric.ball 0 R → ∀ m : ℕ,
        ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ m (f k) p‖ ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ B : ℝ × E → V,
      aCh (fun k => f (sigma k)) B atTop (J ×ˢ univ) := by
  let U (i : ℕ) := J ×ˢ g0.metric.ball 0 ((i : ℝ) + 1)
  have hU (i : ℕ) : IsOpen (U i) := by
    dsimp only [U]
    rw [M36.bf2 g0 (by positivity : 0 < (i : ℝ) + 1)]
    exact hJ.prod Metric.isOpen_ball
  have hmono : Monotone U := by
    intro i j hij p hp
    refine ⟨hp.1, hp.2.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    linarith only [hij']
  obtain ⟨sigma, oO, B, hB⟩ := wMK hU hmono f
    (fun i => hsmooth ((i : ℝ) + 1) (by positivity))
    (fun i K hK hKU m => hbound ((i : ℝ) + 1) (by positivity) K hK hKU m)
  refine ⟨sigma, oO, B, ?_⟩
  simpa only [U, wMM] using hB
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
local notation "V" => aaT 3
noncomputable local instance afcn : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afco : Qk ℝ V :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afcp : Qd (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance afcq : Qk ℝ (afh 3) :=
  Prod.normedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wMT
    (g0 : k5) {T : ℝ} (hT : 0 < T)
    {fseq : ℕ → ℝ × E → V} {b : ℝ × E → V}
    (hconv : aCh fseq b atTop (Ioo 0 T ×ˢ univ))
    (hsymm : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E),
      ∀ᶠ k in atTop, ∀ v w, fseq k p v w = fseq k p w v)
    (hell : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E), ∃ a : ℝ, 0 < a ∧
      ∀ᶠ k in atTop, ∀ v : E, a * ‖v‖ ^ 2 ≤ fseq k p v v)
    (aoC : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E), ∀ᶠ k in atTop,
      Qq (fun t => fseq k (t, p.2))
        (a5C 3 (aax (fun x => fseq k (p.1, x)) p.2)) p.1)
    (ahL : ∀ m : ℕ, ∀ x : E,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x) atTop
        (𝓝 (iteratedFDeriv ℝ m g0.metric.jd x)))
    (aYI : ∀ m : ℕ, ∀ K : Set E, Qj K → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K, ∀ᶠ k in atTop,
        ‖iteratedFDeriv ℝ m (fun y => fseq k (t, y)) x -
          iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x‖ ≤ L * t)
    (kq : ∀ T0 : ℝ, 0 ≤ T0 → T0 < T →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
        ∀ t ∈ Icc 0 T0, ∀ x ∈ g0.metric.ball 0 R,
          dT1 (aax (fun y => fseq k (t, y)) x) ≤ K) :
    ∃ S : ao0 g0, S.lifetime = T ∧
      aCh fseq
        (fun p => (S.flow.metric p.1).jd p.2) atTop
        (Ioo 0 T ×ˢ univ) := by
  let B := ebo g0.metric.jd b
  have hzero : (fun x => B (0, x)) = g0.metric.jd :=
    jOU _ _
  have dNf : aCh fseq B atTop (Ioo 0 T ×ˢ univ) :=
    hconv.congr (fun _ _ _ => rfl) (prA _ _ T)
  have hg0 : Qo ℝ ∞ g0.metric.jd :=
    contDiff_iff_contDiffAt.mpr g0.metric.afL
  have oD : ∀ t ∈ Ico 0 T, Qp ℝ ∞ (fun x => B (t, x)) univ :=
    wM0 hg0 hconv.smooth
  have qO : ∀ m : ℕ, ContinuousOn
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (Ico 0 T ×ˢ univ) :=
    wM1 hT hg0 hconv ahL aYI
  have a8J : ∀ t ∈ Ico 0 T, ∀ x v w, B (t, x) v w = B (t, x) w v := by
    intro t ht x v w
    rcases eq_or_lt_of_le ht.1 with fGJ | eTN
    · subst t
      rw [congrFun hzero x]
      exact g0.metric.symm x v w
    · exact wMC dNf hsymm
        ⟨⟨eTN, ht.2⟩, mem_univ x⟩ v w
  have am1 : ∀ t ∈ Ico 0 T, ∀ x v, v ≠ 0 → 0 < B (t, x) v v := by
    intro t ht x v hv
    rcases eq_or_lt_of_le ht.1 with fGJ | eTN
    · subst t
      rw [congrFun hzero x]
      exact g0.metric.pos x v hv
    · have hp : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) :=
        ⟨⟨eTN, ht.2⟩, mem_univ x⟩
      obtain ⟨a, ha, he⟩ := hell (t, x) hp
      exact wMD dNf hp ha he v hv
  have hinv : ∀ p ∈ Ico 0 T ×ˢ (univ : Set E), (B p).IsInvertible := by
    rintro ⟨t, x⟩ ht
    rcases eq_or_lt_of_le ht.1.1 with fGJ | eTN
    · change 0 = t at fGJ
      subst t
      rw [congrFun hzero x]
      exact g0.metric.akx x
    · have hp : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) :=
        ⟨⟨eTN, ht.1.2⟩, ht.2⟩
      obtain ⟨a, ha, he⟩ := hell (t, x) hp
      exact aF4.bu6 ha
        (prx dNf hp he)
  have eTO : ∀ t ∈ Ioo 0 T, ∀ x : E,
      Qq (fun s => B (s, x))
        (a5C 3 (aax (fun y => B (t, y)) x)) t := by
    intro t ht x
    exact wME dNf (p := (t, x))
      (fun p hp => hinv p ⟨Ioo_subset_Ico_self hp.1, hp.2⟩) aoC
      ⟨ht, mem_univ x⟩
  have aHj := wM2 hT dNf.smooth oD qO hinv eTO
  have wM3 : ∀ t ∈ Ico 0 T, ∀ x : E,
      HasDerivWithinAt (fun s => B (s, x))
        (a5C 3 (aax (fun y => B (t, y)) x)) (Ico 0 T) t := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with fGJ | eTN
    · subst t
      exact wM4 hT aHj.continuousOn qO hinv
        (fun s hs y _ => eTO s hs y) (mem_univ x)
    · exact (eTO t ⟨eTN, ht.2⟩ x).hasDerivWithinAt
  obtain ⟨F, hF0, hD0, hcoeff⟩ := wMQ g0 hT B
    (fun t ht => contDiffOn_univ.mp (oD t ht)) a8J am1 aHj
    (fun x => congrFun hzero x) wM3
  have htwo : ∀ t ∈ Ico 0 T, ∀ x : E,
      Tendsto (fun k => aax (fun y => fseq k (t, y)) x) atTop
        (𝓝 (aax (F.metric t).jd x)) := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with fGJ | eTN
    · subst t
      rw [hF0]
      exact pru (fun m _ => ahL m x)
    · rw [hcoeff t ht]
      exact prw dNf (p := (t, x))
        ⟨⟨eTN, ht.2⟩, mem_univ x⟩
  let S : ao0 g0 := {
    lifetime := T
    ayl := hT
    flow := F
    aPW := hF0
    b6J := hD0
    bf1 := wMA
      g0 F (fun k t x => aax (fun y => fseq k (t, y)) x) htwo kq }
  refine ⟨S, rfl, dNf.congr (fun _ _ _ => rfl) ?_⟩
  intro p hp
  exact congrFun (hcoeff p.1 (Ioo_subset_Ico_self hp.1)) p.2
end PoincareMT.rH
end
section
open Set Filter
open scoped ContDiff Topology Manifold
universe u
namespace PoincareMT.rH
section wLQ
variable {E : Type*} [Qd E] [Qk ℝ E]
  [FiniteDimensional ℝ E]
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
local notation "Trilin" => E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
local notation "Jet" => Bilin × Trilin × E
noncomputable local instance : Qd Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qd Trilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ Trilin :=
  ContinuousLinearMap.toNormedSpace
private noncomputable def jOP (J : Jet) : E × E :=
  (J.2.2, -J.1.inverse (asL J.2.1 J.2.2 J.2.2))
private theorem lMB {J : Jet} (hJ : J.1.IsInvertible) :
    Qn ℝ ∞ (jOP (E := E)) J := by
  have hI : Qn ℝ ∞ (fun K : Jet => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  have aCw : Qo ℝ ∞ (fun L : Bilin => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have gn0 : Qo ℝ ∞ (fun L : Trilin => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  have hK : Qn ℝ ∞
      (fun K : Jet => asL K.2.1 K.2.2 K.2.2) J := by
    unfold asL
    fun_prop
  exact (contDiffAt_snd.comp J contDiffAt_snd).prodMk (hI.clm_apply hK).neg
theorem wLR
    {ι : Type*} {l : Filter ι} {apT : ι → E → Bilin} {B : E → Bilin}
    (h : aCh apT B l univ) (hinv : ∀ x, (B x).IsInvertible) :
    aCh (fun i => aMY (apT i))
      (aMY B) l univ := by
  have h0 : aCh (fun i (z : E × E) => apT i z.1)
      (fun z => B z.1) l univ := by
    simpa only [preimage_univ, Function.comp_def, ContinuousLinearMap.coe_fst'] using
      h.comp_continuousLinearMap (ContinuousLinearMap.fst ℝ E E)
  have h1 : aCh (fun i (z : E × E) => fderiv ℝ (apT i) z.1)
      (fun z => fderiv ℝ B z.1) l univ := by
    simpa only [preimage_univ, Function.comp_def, ContinuousLinearMap.coe_fst'] using
      h.fderiv.comp_continuousLinearMap (ContinuousLinearMap.fst ℝ E E)
  have hv : aCh (fun _ : ι => (Prod.snd : E × E → E))
      Prod.snd l univ :=
    aCh.constant isOpen_univ contDiff_snd.contDiffOn
  let U : Set Jet := {J | J.1.IsInvertible}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage continuous_fst
  have o9 : Qp ℝ ∞ (jOP (E := E)) U :=
    fun J hJ => (lMB hJ).contDiffWithinAt
  exact (h0.prodMk (h1.prodMk hv)).ev6 hU o9 (fun z _ => hinv z.1)
theorem wLS
    {ι : Type*} {l : Filter ι} {apT : ι → E → Bilin} {B : E → Bilin}
    (hB : Qo ℝ ∞ B) (hinv : ∀ x, (B x).IsInvertible)
    {K V : Set E} (hK : Qj K) (hV : Qj V)
    (hzero : Qb apT B l K)
    (hone : Qb (fun i => fderiv ℝ (apT i)) (fderiv ℝ B) l K) :
    Qb (fun i => aMY (apT i))
      (aMY B) l (K ×ˢ V) := by
  let U : Set Jet := {J | J.1.IsInvertible}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage continuous_fst
  have yZ : ContinuousOn (jOP (E := E)) U :=
    fun J hJ => (lMB hJ).continuousAt.continuousWithinAt
  let F (i : ι) (z : E × E) : Jet := (apT i z.1, fderiv ℝ (apT i) z.1, z.2)
  let G (z : E × E) : Jet := (B z.1, fderiv ℝ B z.1, z.2)
  have hG : Qm G :=
    (hB.continuous.comp continuous_fst).prodMk
      (((hB.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_fst).prodMk continuous_snd)
  have hF0 : Qb (fun i (z : E × E) => apT i z.1)
      (fun z => B z.1) l (K ×ˢ V) :=
    (hzero.comp Prod.fst).mono (fun _ hz => hz.1)
  have hF1 : Qb (fun i (z : E × E) => fderiv ℝ (apT i) z.1)
      (fun z => fderiv ℝ B z.1) l (K ×ˢ V) :=
    (hone.comp Prod.fst).mono (fun _ hz => hz.1)
  have abx : Qb (fun _ : ι => (Prod.snd : E × E → E)) Prod.snd l (K ×ˢ V) :=
    Metric.tendstoUniformlyOn_iff.mpr fun epsilon hepsilon =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
  have fO : Qb
      (fun i (z : E × E) => (fderiv ℝ (apT i) z.1, z.2))
      (fun z => (fderiv ℝ B z.1, z.2)) l (K ×ˢ V) := by
    intro u hu
    exact (tendsto_id.prodMk tendsto_id).eventually ((hF1.prodMk abx) u hu)
  have hFG : Qb F G l (K ×ˢ V) := by
    intro u hu
    exact (tendsto_id.prodMk tendsto_id).eventually ((hF0.prodMk fO) u hu)
  exact yZ.iqA hU
    ((hK.prod hV).image hG) (fun z _ => hinv z.1) hFG
set_option maxHeartbeats 800000 in
theorem wLT
    {ι : Type*} {l : Filter ι} {apT : ι → E → Bilin} {B : E → Bilin}
    (hB : Qo ℝ ∞ B) (hinv : ∀ x, (B x).IsInvertible)
    {K V : Set E} (hK : Qj K) (hV : Qj V)
    (eJc : ∀ᶠ i in l, ∀ x ∈ K, Qn ℝ ∞ (apT i) x)
    (hzero : Qb apT B l K)
    (hone : Qb (fun i => fderiv ℝ (apT i)) (fderiv ℝ B) l K)
    (htwo : Qb (fun i => fderiv ℝ (fderiv ℝ (apT i)))
      (fderiv ℝ (fderiv ℝ B)) l K) :
    Qb (fun i => fderiv ℝ (aMY (apT i)))
      (fderiv ℝ (aMY B)) l (K ×ˢ V) := by
  let J (C : E → Bilin) (z : E × E) : Jet := (C z.1, fderiv ℝ C z.1, z.2)
  let D (p : Trilin × (E →L[ℝ] Trilin)) : (E × E) →L[ℝ] Jet :=
    (p.1.comp (ContinuousLinearMap.fst ℝ E E)).prod
      ((p.2.comp (ContinuousLinearMap.fst ℝ E E)).prod (ContinuousLinearMap.snd ℝ E E))
  have hD : Qm D := by
    have fO : Qm (fun p : Trilin × (E →L[ℝ] Trilin) =>
        p.1.comp (ContinuousLinearMap.fst ℝ E E)) := continuous_fst.clm_comp_const _
    have kJ : Qm (fun p : Trilin × (E →L[ℝ] Trilin) =>
        p.2.comp (ContinuousLinearMap.fst ℝ E E)) := continuous_snd.clm_comp_const _
    have hpair : Qm (fun p : Trilin × (E →L[ℝ] Trilin) =>
        (p.2.comp (ContinuousLinearMap.fst ℝ E E)).prod (ContinuousLinearMap.snd ℝ E E)) :=
      (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := E × E) (F := Trilin) (G := E)).continuous.comp
        (kJ.prodMk continuous_const)
    exact (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := E × E)
      (F := Bilin) (G := Trilin × E)).continuous.comp (fO.prodMk hpair)
  have hDJ {C : E → Bilin} {z : E × E} (hC : Qn ℝ ∞ C z.1) :
      HasFDerivAt (J C)
        (D (fderiv ℝ C z.1, fderiv ℝ (fderiv ℝ C) z.1)) z := by
    exact ((hC.differentiableAt (by simp)).hasFDerivAt.comp z hasFDerivAt_fst).prodMk
      ((((hC.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
        z hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hJ : Qo ℝ ∞ (J B) :=
    (hB.comp contDiff_fst).prodMk
      (((hB.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).prodMk contDiff_snd)
  have hJ0 : Qb (fun i => J (apT i)) (J B) l (K ×ˢ V) := by
    have h0 := (hzero.comp Prod.fst).mono (fun _ hz => hz.1 : K ×ˢ V ⊆ Prod.fst ⁻¹' K)
    have h1 := (hone.comp Prod.fst).mono (fun _ hz => hz.1 : K ×ˢ V ⊆ Prod.fst ⁻¹' K)
    have hv : Qb (fun _ : ι => (Prod.snd : E × E → E)) Prod.snd l (K ×ˢ V) :=
      Metric.tendstoUniformlyOn_iff.mpr fun epsilon hepsilon =>
        Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
    exact h0.eTA (h1.eTA hv)
  have hpair : Qb
      (fun i (z : E × E) => (fderiv ℝ (apT i) z.1, fderiv ℝ (fderiv ℝ (apT i)) z.1))
      (fun z : E × E => (fderiv ℝ B z.1, fderiv ℝ (fderiv ℝ B) z.1)) l (K ×ˢ V) :=
    ((hone.eTA htwo).comp Prod.fst).mono (fun _ hz => hz.1)
  have hdB : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have wLU : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ B)) := hdB.fderiv_right (by simp)
  have cS2 : Qm
      (fun z : E × E => (fderiv ℝ B z.1, fderiv ℝ (fderiv ℝ B) z.1)) :=
    (hdB.continuous.comp continuous_fst).prodMk (wLU.continuous.comp continuous_fst)
  have hJD := hD.continuousOn.iqA isOpen_univ
    ((hK.prod hV).image cS2) (fun _ _ => mem_univ _) hpair
  have hJ1 : Qb (fun i => fderiv ℝ (J (apT i))) (fderiv ℝ (J B))
      l (K ×ˢ V) := by
    rw [Metric.tendstoUniformlyOn_iff] at hJD ⊢
    intro epsilon hepsilon
    filter_upwards [eJc, hJD epsilon hepsilon] with i hi zL
    intro z hz
    have hiD : fderiv ℝ (J (apT i)) z =
        D (fderiv ℝ (apT i) z.1, fderiv ℝ (fderiv ℝ (apT i)) z.1) :=
      (hDJ (C := apT i) (z := z) (hi z.1 hz.1)).fderiv
    have hmD : fderiv ℝ (J B) z = D (fderiv ℝ B z.1, fderiv ℝ (fderiv ℝ B) z.1) :=
      (hDJ (C := B) (z := z) hB.contDiffAt).fderiv
    rw [hiD, hmD]
    exact zL z hz
  let U : Set Jet := {z | z.1.IsInvertible}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage continuous_fst
  have o9 : Qp ℝ 1 (jOP (E := E)) U := fun z hz =>
    ((lMB hz).of_le (by simp)).contDiffWithinAt
  exact poW (hK.prod hV) hU
    (fun _ _ => hJ.contDiffAt.of_le (by simp)) o9 (fun z _ => hinv z.1)
    (eJc.mono fun i hi z hz => (hDJ (hi z.1 hz.1)).differentiableAt) hJ0 hJ1
end wLQ
section wLV
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance : Qd Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem pqv
    (g₀ : k5)
    (S : ℕ → l5.{u})
    (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
    (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ)
    (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
    (jh : Tendsto eta atTop (𝓝 0)) :
    aCh (fun n => (Q n).a0U)
      g₀.metric.jd atTop univ where
  isOpen := isOpen_univ
  smooth := (contDiff_iff_contDiffAt.mpr g₀.metric.afL).contDiffOn
  bMy K hK _ := by
    obtain ⟨delta, hdelta, hdomain⟩ := flw g₀ hK 0
    filter_upwards [jh.eventually (gt_mem_nhds hdelta)] with n hn
    intro x hx
    exact (Q n).flx.contDiffAt
      ((Q n).toPartialDiffeomorph.open_source.mem_nhds
        ((hdomain (eta n) (Q n).aIP hn.le).2 hx))
  aX1 j _ hK _ := gE2 g₀ S g tip scale eta Q jh j hK
theorem wLW
    (g₀ : k5)
    (S : ℕ → l5.{u})
    (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
    (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ)
    (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
    (jh : Tendsto eta atTop (𝓝 0)) :
    aCh (fun n => aMY (Q n).a0U)
      (aMY g₀.metric.jd) atTop univ :=
  wLR
    (pqv g₀ S g tip scale eta Q jh)
    g₀.metric.akx
theorem wLX
    (g₀ : k5)
    (S : ℕ → l5.{u})
    (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
    (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ)
    (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
    (jh : Tendsto eta atTop (𝓝 0))
    {K V : Set E} (hK : Qj K) (hV : Qj V) :
    Qb (fun n => aMY (Q n).a0U)
      (aMY g₀.metric.jd) atTop (K ×ˢ V) := by
  have hzero : Qb (fun n => (Q n).a0U)
      g₀.metric.jd atTop K := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn
        (gE2 g₀ S g tip scale eta Q jh 0 hK)
  have hone : Qb (fun n => fderiv ℝ (Q n).a0U)
      (fderiv ℝ g₀.metric.jd) atTop K := by
    have he (B : E → Bilin) :
        (fun x => continuousMultilinearCurryFin1 ℝ E Bilin (iteratedFDeriv ℝ 1 B x)) =
          fderiv ℝ B := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simpa only [Function.comp_def, he] using
      (continuousMultilinearCurryFin1 ℝ E Bilin).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (gE2 g₀ S g tip scale eta Q jh 1 hK)
  exact wLS
    (contDiff_iff_contDiffAt.mpr g₀.metric.afL)
    g₀.metric.akx hK hV hzero hone
theorem wLY
    (g₀ : k5)
    (S : ℕ → l5.{u})
    (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
    (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ)
    (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
    (jh : Tendsto eta atTop (𝓝 0))
    {K V : Set E} (hK : Qj K) (hV : Qj V) :
    Qb (fun n => fderiv ℝ (aMY (Q n).a0U))
      (fderiv ℝ (aMY g₀.metric.jd)) atTop (K ×ˢ V) := by
  have nQ := gE2 g₀ S g tip scale eta Q jh
  have hzero : Qb (fun n => (Q n).a0U)
      g₀.metric.jd atTop K := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn (nQ 0 hK)
  have hone := poV (nQ 1 hK)
  have htwo := poV
    (lLl (nQ 2 hK))
  obtain ⟨delta, hdelta, hdomain⟩ := flw g₀ hK 0
  have hsmooth : ∀ᶠ n in atTop, ∀ x ∈ K, Qn ℝ ∞ (Q n).a0U x := by
    filter_upwards [jh.eventually (gt_mem_nhds hdelta)] with n hn
    intro x hx
    exact (Q n).flx.contDiffAt
      ((Q n).toPartialDiffeomorph.open_source.mem_nhds
        ((hdomain (eta n) (Q n).aIP hn.le).2 hx))
  exact wLT
    (contDiff_iff_contDiffAt.mpr g₀.metric.afL)
    g₀.metric.akx hK hV hsmooth hzero hone htwo
end wLV
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem gE0 (g : RiemannianMetric n M)
    {a e : E → M} {f : E → E} {x : E}
    (he : MDifferentiableAt (𝓡 n) (𝓡 n) e (f x))
    (hf : DifferentiableAt ℝ f x) (hcomp : e ∘ f =ᶠ[𝓝 x] a) (v w : E) :
    g.c7 a x v w =
      g.c7 e (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hd := mfderiv_comp x he hf.mdifferentiableAt
  rw [hcomp.mfderiv_eq, mfderiv_eq_fderiv] at hd
  have hv := congrArg (fun D => D v) hd
  have hw := congrArg (fun D => D w) hd
  change g.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v) (mfderiv (𝓡 n) (𝓡 n) a x w) =
    g.inner (e (f x))
      (mfderiv (𝓡 n) (𝓡 n) e (f x) (fderiv ℝ f x v))
      (mfderiv (𝓡 n) (𝓡 n) e (f x) (fderiv ℝ f x w))
  simp only [TangentSpace] at hv hw ⊢
  rw [hv, hw]
  exact congrArg (fun y : M => g.inner y
    (mfderiv (𝓡 n) (𝓡 n) e (f x) (fderiv ℝ f x v))
    (mfderiv (𝓡 n) (𝓡 n) e (f x) (fderiv ℝ f x w))) hcomp.self_of_nhds.symm
private theorem pq3
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (p : M)
    {x : E} (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hxe : (extChartAt (𝓡 n) p).symm x ∈ e.target) :
    Qn ℝ ∞ (fun y => e.symm ((extChartAt (𝓡 n) p).symm y)) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hxe)).comp x
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx))
private theorem wLA
    (g : RiemannianMetric n M)
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (p : M)
    {x : E} (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hxe : (extChartAt (𝓡 n) p).symm x ∈ e.target) (v w : E) :
    g.c7 (extChartAt (𝓡 n) p).symm x v w =
      g.c7 e (e.symm ((extChartAt (𝓡 n) p).symm x))
        (fderiv ℝ (fun y => e.symm ((extChartAt (𝓡 n) p).symm y)) x v)
        (fderiv ℝ (fun y => e.symm ((extChartAt (𝓡 n) p).symm y)) x w) := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx)
  have he := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hxe))
  apply g.gE0 (he.mdifferentiableAt (by simp))
    ((pq3 e p hx hxe).differentiableAt (by simp))
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hxe)] with y hy
  exact e.right_inv hy
theorem wLB
    (g : RiemannianMetric n M)
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) (p : M)
    {q w : ℝ → E} {t : ℝ}
    (hqt : q t ∈ (extChartAt (𝓡 n) p).target)
    (hqe : (extChartAt (𝓡 n) p).symm (q t) ∈ e.target)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w
      (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
        (q t) (w t) (w t)) t) :
    let f := fun y => e.symm ((extChartAt (𝓡 n) p).symm y)
    HasDerivAt (fun s => f (q s)) (fderiv ℝ f (q t) (w t)) t ∧
      HasDerivAt (fun s => fderiv ℝ f (q s) (w s))
        (-ajp (g.c7 e) (f (q t))
          (fderiv ℝ f (q t) (w t)) (fderiv ℝ f (q t) (w t))) t := by
  let f := fun y => e.symm ((extChartAt (𝓡 n) p).symm y)
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqt)
  have he := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hqe))
  have d7 : ∀ᶠ y in 𝓝 (q t), ∀ v w,
      g.c7 (extChartAt (𝓡 n) p).symm y v w =
        g.c7 e (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hqt,
      hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hqe)] with y hy hye v w
    exact wLA g e p hy hye v w
  have aVs := g.aDh p hqt
  have heD : e.toOpenPartialHomeomorph.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨e.mdifferentiableOn (by simp), e.symm.mdifferentiableOn (by simp)⟩
  have aHi := g.aVi (heD.mfderiv_injective (e.map_target hqe))
  have hsurj : Function.Surjective (fderiv ℝ f (q t)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    intro v w hvw
    apply aVs.injective
    ext z
    change fderiv ℝ f (q t) v = fderiv ℝ f (q t) w at hvw
    rw [d7.self_of_nhds v z, d7.self_of_nhds w z, hvw]
  exact jfM
    ((g.aii hc).differentiableAt (by simp))
    ((g.aii he).differentiableAt (by simp)) aVs aHi
    (fun v w => g.symm _ _ _) (pq3 e p hqt hqe)
    hsurj d7 hq hw
theorem og.wLC
    {g : RiemannianMetric n M} {γ : ℝ → M} {S : Set ℝ}
    (hγ : g.og γ S)
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞) {t : ℝ} (ht : t ∈ S)
    (he : γ t ∈ e.target) :
    Qq (fun s => (e.symm (γ s), deriv (fun u => e.symm (γ u)) s))
      (aMY (g.c7 e)
        (e.symm (γ t), deriv (fun u => e.symm (γ u)) t)) t := by
  let p := γ t
  let c := extChartAt (𝓡 n) p
  let q := fun u => c (γ u)
  let f := fun y => e.symm (c.symm y)
  let W := fun u => fderiv ℝ f (q u) (deriv q u)
  obtain ⟨J, hJ, htJ, ow⟩ := hγ.eJj ht
  have hsource : γ t ∈ c.source := mem_extChartAt_source p
  have hsrc : ∀ᶠ u in 𝓝 t, γ u ∈ c.source :=
    (hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hsource)
  have htarget : ∀ᶠ u in 𝓝 t, γ u ∈ e.target :=
    (hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds he)
  have heq : (fun u => f (q u)) =ᶠ[𝓝 t] (fun u => e.symm (γ u)) := by
    filter_upwards [hsrc] with u hu
    exact congrArg e.symm (c.left_inv hu)
  have apo {u : ℝ} (huJ : u ∈ J) (hus : γ u ∈ c.source) (hue : γ u ∈ e.target) :
      Qq (fun s => f (q s)) (W u) u ∧
        Qq W (-ajp (g.c7 e)
          (f (q u)) (W u) (W u)) u := by
    have jU := ow.aQV huJ p hus
    exact g.wLB e p (c.map_source hus)
      (by
        change c.symm (q u) ∈ e.target
        simpa only [q, c.left_inv hus] using hue) jU.1 jU.2
  have abx : deriv (fun u => e.symm (γ u)) =ᶠ[𝓝 t] W := by
    filter_upwards [hJ.mem_nhds htJ, hsrc, htarget, heq.deriv] with u huJ hus hue hdu
    exact hdu.symm.trans (apo huJ hus hue).1.deriv
  obtain ⟨hp, hv⟩ := apo htJ hsource he
  have hpos : Qq (fun u => e.symm (γ u))
      (deriv (fun u => e.symm (γ u)) t) t := by
    rw [abx.self_of_nhds]
    exact hp.congr_of_eventuallyEq heq.symm
  have hacc : Qq (deriv (fun u => e.symm (γ u)))
      (-ajp (g.c7 e) (e.symm (γ t))
        (deriv (fun u => e.symm (γ u)) t) (deriv (fun u => e.symm (γ u)) t)) t := by
    have hpoint : f (q t) = e.symm (γ t) := heq.self_of_nhds
    rw [abx.self_of_nhds, ← hpoint]
    exact hv.congr_of_eventuallyEq abx
  exact hpos.prodMk hacc
end PoincareMT.RiemannianMetric
namespace PoincareMT.azy
universe u
theorem wLD
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
    (Q : azy g₀ S g tip scale eta) {γ : ℝ → S.carrier} {I : Set ℝ}
    (hγ : (aEY g (scale⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr Q.iO))).og γ I)
    {t : ℝ} (ht : t ∈ I) (lC : γ t ∈ Q.map '' g₀.metric.ball 0 eta⁻¹) :
    Qq (fun s => (Q.inverse (γ s), deriv (fun u => Q.inverse (γ u)) s))
      (aMY Q.a0U
        (Q.inverse (γ t), deriv (fun u => Q.inverse (γ u)) t)) t :=
  hγ.wLC Q.toPartialDiffeomorph ht lC
end PoincareMT.azy
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wIV {K D : ℝ} (hK : 0 < K) (hD : 0 < D) :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [Qc M] [Qe E M]
        [Qh (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ h : ℝ, 0 < h → N.connection.aF N.center * h ^ 2 ≤ K →
      ∀ p ∈ N.lK, g.ball p (h * D) ⊆ N.carrier := by
  have yT : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min (1 / 12) (1 / (4 * D * Real.sqrt (2 * K))),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro M _ _ _ _ g N cQ h hh jg p hp
  have oQ := cQ.trans (min_le_left _ _)
  have hsize := cQ.trans (min_le_right _ _)
  let c := (1 - 6 * N.epsilon) / N.connection.aF N.center
  have hc : 0 < c := div_pos (by linarith) N.aiy
  have aek : (h / Real.sqrt (2 * K)) ^ 2 ≤ c := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * K)]
    change h ^ 2 / (2 * K) ≤ (1 - 6 * N.epsilon) / N.connection.aF N.center
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * K) N.aiy]
    have hprod := mul_nonneg hK.le (show 0 ≤ 1 / 2 - 6 * N.epsilon by linarith)
    nlinarith
  have wIW : h / Real.sqrt (2 * K) ≤ Real.sqrt c := by
    nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg c, div_pos hh yT]
  have hinv : 4 * D * Real.sqrt (2 * K) ≤ N.epsilon⁻¹ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * D * Real.sqrt (2 * K))).mp hsize
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    nlinarith
  have oT : 2 * D * Real.sqrt (2 * K) ≤ N.epsilon⁻¹ / 2 := by linarith
  have aao : h * D < Real.sqrt c * (N.epsilon⁻¹ / 2) := by
    calc
      h * D < 2 * h * D := by nlinarith [mul_pos hh hD]
      _ = (h / Real.sqrt (2 * K)) * (2 * D * Real.sqrt (2 * K)) := by
        field_simp
      _ ≤ Real.sqrt c * (N.epsilon⁻¹ / 2) :=
        mul_le_mul wIW oT (by positivity) (Real.sqrt_nonneg c)
  intro y hy
  apply wIX N oQ hp
  exact hy.trans_le (ENNReal.ofReal_le_ofReal aao.le)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance ae9x :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9y :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem fUN
    {M : Type*} [Qc M] [Qe E M]
    [Qh (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) :
    aFc (aax (g.c7 f) x) =
      D.aF (f x) := by
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    RiemannianMetric.aIZ hU hx (g.c7 f)
      (fun y hy => (g.aii
        (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
      (fun y _ a b => g.symm (f y) _ _)
      (fun y hy a ha => by
        apply g.pos (f y)
        intro hz
        apply ha
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hV.mem_nhds hxV) d7
  have htwo : aax gE.jd x =
      aax (g.c7 f) x := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [← htwo, ev9 DE]
  exact (iqF DE D
    (hf.contMDiffAt (hU.mem_nhds hx))
    (eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hinv y (hVU hy)))
    (eventually_of_mem (hV.mem_nhds hxV)
      (fun y hy a b => congrArg (fun B => B a b) (d7 y hy)))).1.symm
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem ppW
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF) :
    Tendsto (fun t => (event.aiO.connection t).aF q) (𝓝[<] T)
      (𝓝 (event.aZZ.aF (event.aaA.map q))) := by
  let c := extChartAt (𝓡 3) q
  let U := c.target ∩ c.symm ⁻¹' event.aBF
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) event.aBF_open
  have lC : U ⊆ c.target := inter_subset_left
  have l7 : c.symm '' U ⊆ event.aBF := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hc : Qi (𝓡 3) (𝓡 3) ∞ c.symm U :=
    (contMDiffOn_extChartAt_symm q).mono lC
  have hf : Qi (𝓡 3) (𝓡 3) ∞ (event.aaA.map ∘ c.symm) U :=
    event.aaA.agA.comp hc (fun x hx => hx.2)
  have hi (x : E) (hx : x ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (lC hx)
  have hj (x : E) (hx : x ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ c.symm) x).IsInvertible := by
    have hreg : c.symm x ∈ interior event.aBF :=
      event.aBF_open.interior_eq.symm ▸ hx.2
    have hl := (dTQ event.aaA).isLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ hreg
    have hli : (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (c.symm x)).IsInvertible :=
      ⟨hl.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hd := event.aaA.agA.contMDiffAt
      (event.aBF_open.mem_nhds hx.2)
    rw [mfderiv_comp x (hd.mdifferentiableAt (by simp))
      ((hc.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact hli.comp (hi x hx)
  have hcx : c.symm (c q) = q := c.left_inv (mem_extChartAt_source q)
  have hx : c q ∈ U := ⟨c.map_source (mem_extChartAt_source q), by
    change c.symm (c q) ∈ event.aBF
    rwa [hcx]⟩
  have hconv := lLS event.cm7 q hq
    hU lC l7 hf hx
  have hscalar := (ctD
    (event.ani.aVi (hj (c q) hx).injective)).continuousAt
      |>.tendsto.comp hconv
  have yA (t : ℝ) := fUN
    (event.aiO.metric t) (event.aiO.connection t) hU hc hi hx
  have lLT := fUN
    event.ani event.aZZ hU hf hj hx
  change Tendsto (fun t => aFc
    (aax ((event.aiO.metric t).c7 c.symm) (c q)))
    (𝓝[<] T) (𝓝 (aFc (aax
      (event.ani.c7 (event.aaA.map ∘ c.symm))
      (c q)))) at hscalar
  simpa only [yA, lLT, Function.comp_apply, hcx] using hscalar
theorem wIk
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF)
    {L : ℝ} (hbound : ∀ᶠ t in 𝓝[<] T,
      (event.aiO.connection t).aF q ≤ L) :
    event.aZZ.aF (event.aaA.map q) ≤ L :=
  le_of_tendsto (ppW event hq) hbound
end PoincareMT.rH
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 800000 in
theorem ppv {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 4)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (aUL g h) j) x ≤ epsilon)
    (d u v w : E) :
    |h.inner x (dEe g h x d u v) w| ≤
      ((3 / 2 : ℝ) * epsilon + 2 * epsilon ^ 2) *
        (g.cV x d * g.cV x u * g.cV x v * g.cV x w) := by
  let P := g.cV x d * g.cV x u * g.cV x v * g.cV x w
  have kJ (a b c e : E) :
      |D.aaC (aUL g h) 2 x ![a, b, c, e]| ≤
        epsilon * (g.cV x a * g.cV x b *
          g.cV x c * g.cV x e) := by
    simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one, mul_assoc] using
      ebf D 2 x (yJ 2 le_rfl) ![a, b, c, e]
  have fO := ebf D 1 x (yJ 1 (by omega))
    ![d, a5P g h x u v, w]
  simp only [aO.aaC, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one] at fO
  have hc := ppw D D' x hepsilon cQ
    (yJ 0 (by omega)) (yJ 1 (by omega)) u v
  have a1l : |D.j7 (aUL g h) x
      ![d, a5P g h x u v, w]| ≤ 2 * epsilon ^ 2 * P := by
    calc
      _ ≤ epsilon * (g.cV x d *
          (g.cV x (a5P g h x u v) * g.cV x w)) := fO
      _ = (epsilon * g.cV x d * g.cV x w) *
          g.cV x (a5P g h x u v) := by ring
      _ ≤ (epsilon * g.cV x d * g.cV x w) *
          (2 * epsilon * (g.cV x u * g.cV x v)) :=
        mul_le_mul_of_nonneg_left hc
          (mul_nonneg (mul_nonneg hepsilon (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      _ = 2 * epsilon ^ 2 * P := by dsimp [P]; ring
  have heq := wHt D D' x d u v w
  have habs : |2 * h.inner x (dEe g h x d u v) w| ≤
      |D.aaC (aUL g h) 2 x ![d, u, v, w]| +
      |D.aaC (aUL g h) 2 x ![d, v, w, u]| +
      |D.aaC (aUL g h) 2 x ![d, w, u, v]| +
      2 * |D.j7 (aUL g h) x
        ![d, a5P g h x u v, w]| := by
    rw [heq]
    calc
      _ ≤ |_ - _| + |2 * D.j7 (aUL g h) x
          ![d, a5P g h x u v, w]| := abs_sub _ _
      _ ≤ (|_| + |_| + |_|) + |2 * D.j7 (aUL g h) x
          ![d, a5P g h x u v, w]| :=
        add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
      _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  have h1 : |D.aaC (aUL g h) 2 x ![d, u, v, w]| ≤
      epsilon * P := kJ d u v w
  have h2 : |D.aaC (aUL g h) 2 x ![d, v, w, u]| ≤
      epsilon * P := (kJ d v w u).trans_eq (by dsimp [P]; ring)
  have h3 : |D.aaC (aUL g h) 2 x ![d, w, u, v]| ≤
      epsilon * P := (kJ d w u v).trans_eq (by dsimp [P]; ring)
  have hsum := habs.trans (add_le_add
    (add_le_add (add_le_add h1 h2) h3)
    (mul_le_mul_of_nonneg_left a1l (by norm_num : (0 : ℝ) ≤ 2)))
  change |h.inner x (dEe g h x d u v) w| ≤
    ((3 / 2 : ℝ) * epsilon + 2 * epsilon ^ 2) * P
  linarith only [hsum]
set_option maxHeartbeats 800000 in
theorem jN1 {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon K : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 4)
    (kq : D.iQ x ≤ K)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (aUL g h) j) x ≤ epsilon)
    (u v w z : E) :
    |D'.jW x u v w z - D.jW x u v w z| ≤
      ((K + 3) * epsilon + 10 * epsilon ^ 2) *
        (g.cV x u * g.cV x v * g.cV x w * g.cV x z) := by
  let P := g.cV x u * g.cV x v * g.cV x w * g.cV x z
  have hp (a : E) : 0 ≤ g.cV x a := Real.sqrt_nonneg _
  have afR (a b c d : E) :
      |h.inner x (a5P g h x a (a5P g h x b c)) d| ≤
        3 * epsilon ^ 2 *
          (g.cV x a * g.cV x b * g.cV x c * g.cV x d) := by
    have hh := ppx D D' x (yJ 1 (by omega))
      a (a5P g h x b c) d
    have hc := ppw D D' x hepsilon cQ
      (yJ 0 (by omega)) (yJ 1 (by omega)) b c
    calc
      _ ≤ (3 / 2 : ℝ) * epsilon * (g.cV x a *
          g.cV x (a5P g h x b c) * g.cV x d) := hh
      _ = ((3 / 2 : ℝ) * epsilon * g.cV x a * g.cV x d) *
          g.cV x (a5P g h x b c) := by ring
      _ ≤ ((3 / 2 : ℝ) * epsilon * g.cV x a * g.cV x d) *
          (2 * epsilon * (g.cV x b * g.cV x c)) :=
        mul_le_mul_of_nonneg_left hc
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hepsilon) (hp a)) (hp d))
      _ = _ := by ring
  have hzero := ebf D 0 x (yJ 0 (by omega))
    ![D.curvature x u v z, w]
  simp! only [Nat.add_zero, aO.aaC, aUL,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
  have hR := (D.g7Q x u v z).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kq (hp u)) (hp v)) (hp z))
  have hbase : |h.inner x (D.curvature x u v z) w - g.inner x (D.curvature x u v z) w| ≤
      K * epsilon * P := by
    calc
      _ ≤ epsilon * (g.cV x (D.curvature x u v z) * g.cV x w) := hzero
      _ = (epsilon * g.cV x w) * g.cV x (D.curvature x u v z) := by ring
      _ ≤ (epsilon * g.cV x w) *
          (K * g.cV x u * g.cV x v * g.cV x z) :=
        mul_le_mul_of_nonneg_left hR (mul_nonneg hepsilon (hp w))
      _ = K * epsilon * P := by dsimp [P]; ring
  have h1 := ppv D D' x hepsilon cQ yJ u v z w
  have h2 := ppv D D' x hepsilon cQ yJ v u z w
  have h3 := afR u v z w
  have h4 := afR v u z w
  have hid : D'.jW x u v w z - D.jW x u v w z =
      (h.inner x (D.curvature x u v z) w - g.inner x (D.curvature x u v z) w) +
      h.inner x (dEe g h x u v z) w -
      h.inner x (dEe g h x v u z) w +
      h.inner x (a5P g h x u (a5P g h x v z)) w -
      h.inner x (a5P g h x v (a5P g h x u z)) w := by
    unfold aO.jW
    rw [wHp D D']
    simp! only [map_add, map_sub, add_apply, sub_apply]
    ring!
  rw [hid]
  calc
    _ ≤ |h.inner x (D.curvature x u v z) w - g.inner x (D.curvature x u v z) w| +
        |h.inner x (dEe g h x u v z) w| +
        |h.inner x (dEe g h x v u z) w| +
        |h.inner x (a5P g h x u (a5P g h x v z)) w| +
        |h.inner x (a5P g h x v (a5P g h x u z)) w| := by
      exact (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := by
      dsimp [P] at hbase
      nlinarith! only [hbase, h1, h2, h3, h4]
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem jN2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} [Qc X] [Qe E X] [Qh (𝓡 3) ∞ X]
        {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon),
        epsilon ≤ 1 / 2 → 4 ≤ ⌊epsilon⁻¹⌋₊ → ∀ p : R.model.carrier,
        ∃ (f : E → X) (V : Set E) (gB : RiemannianMetric 3 E) (DB : aO gB),
          f 0 = R.forward p ∧ IsOpen V ∧ (0 : E) ∈ V ∧
          Qi (𝓡 3) (𝓡 3) ∞ f V ∧
          (∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) ∧
          DB.iQ 0 ≤ 9 ∧
          (∀ u v : E, DB.jW 0 u v u v =
            gB.inner 0 u u * gB.inner 0 v v - gB.inner 0 u v ^ 2) ∧
          ∀ gE : RiemannianMetric 3 E,
            gE.jd =ᶠ[𝓝 0]
              (fun y => R.scale • g.c7 f y) →
            (∀ j ≤ 4, ‖iteratedFDeriv ℝ j gE.jd 0‖ ≤ C) ∧
              (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gE.inner 0 v v) ∧
              ∀ j ≤ 4, gB.acp (DB.aaC (k := 2)
                (fun y v => gE.inner y (v 0) (v 1) - gB.inner y (v 0) (v 1)) j) 0 ≤
                  epsilon := by
  obtain ⟨r, hr, B, hB, oq⟩ := wHb
  let B0 : ℝ := 1 + ∑ j : Fin 6, B j
  have hB0 (j : ℕ) (hj : j ≤ 5) : B j ≤ B0 := by
    have h := Finset.single_le_sum (f := fun l : Fin 6 => B l) (fun l _ => hB l)
      (Finset.mem_univ (⟨j, by omega⟩ : Fin 6))
    dsimp [B0]
    linarith
  choose A hA hbound using fun j : Fin 5 => lLs j
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num) B0
  let C : ℝ := 1 + ∑ j : Fin 5, (A j + B j)
  have hsum : 0 ≤ ∑ j : Fin 5, (A j + B j) :=
    Finset.sum_nonneg fun j _ => add_nonneg (hA j).le (hB j)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro X _ _ _ g epsilon R cQ horder p
  obtain ⟨e, he0, he, hinv, hnorm, _, qO⟩ :=
    oq R.afY R.aCP R.bSX R.bPl p
  have hzero : (0 : E) ∈ Metric.ball 0 (2 * r) := Metric.mem_ball_self (by positivity)
  have hcoeff : Qp ℝ ∞ (R.afY.c7 e)
      (Metric.ball 0 (2 * r)) := fun x hx =>
    (R.afY.aii
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx))).contDiffWithinAt
  obtain ⟨gB, DB, V, hV, h0V, hVU, d7⟩ :=
    RiemannianMetric.aIZ Metric.isOpen_ball hzero
      (R.afY.c7 e) hcoeff
      (fun x _ v w => R.afY.symm (e x) _ _)
      (fun x hx v hv => by
        apply R.afY.pos (e x)
        intro hz
        apply hv
        apply (hinv x hx).injective
        rw [map_zero]
        convert! hz using 1)
  have acP : gB.jd =ᶠ[𝓝 0] R.afY.c7 e :=
    eventually_of_mem (hV.mem_nhds h0V) d7
  have hinner (v w : E) : gB.inner 0 v w = inner ℝ v w :=
    (congrArg (fun H => H v w) acP.self_of_nhds).trans (hnorm v w)
  have hbase (j : ℕ) : ‖iteratedFDeriv ℝ j gB.jd 0‖ ≤ B j := by
    rw [(acP.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    exact qO j 0 (Metric.mem_closedBall_self hr.le)
  have hframe (b : Fin 3) :
      gB.cV 0 (EuclideanSpace.basisFun (Fin 3) ℝ b) ≤ 1 := by
    simp only [RiemannianMetric.cV, hinner, real_inner_self_eq_norm_sq,
      OrthonormalBasis.norm_eq_one, one_pow, Real.sqrt_one, le_refl]
  let f : E → X := R.forward ∘ e
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 (2 * r)) :=
    R.aa6.comp_contMDiffOn he
  have ppe := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)
  have bdi : ∀ᶠ y in 𝓝 (0 : E), (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hzero) hinv
  have dTV : ∀ᶠ y in 𝓝 (0 : E), ∀ u v : E,
      gB.inner y u v = R.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y u) (mfderiv (𝓡 3) (𝓡 3) e y v) :=
    acP.mono fun y hy u v => congrArg (fun H => H u v) hy
  have kq : DB.iQ 0 ≤ 9 := by
    rw [DB.em8 R.aCP
      ppe bdi dTV]
    exact lLr R.aCP
      R.bPl (e 0)
  have acN (u v : E) : DB.jW 0 u v u v =
      gB.inner 0 u u * gB.inner 0 v v - gB.inner 0 u v ^ 2 := by
    rw [DB.cqU R.aCP
      ppe bdi dTV,
      jN5 R.aCP R.bPl]
    rw [← dTV.self_of_nhds u u, ← dTV.self_of_nhds v v,
      ← dTV.self_of_nhds v u, ← dTV.self_of_nhds u v, gB.symm 0 v u]
    ring
  refine ⟨f, V, gB, DB, by simp only [f, Function.comp_apply, he0],
    hV, h0V, hf.mono hVU, ?_, kq, acN, ?_⟩
  · intro y hy
    exact wG9 R
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hVU hy))) (hinv y (hVU hy))
  intro gE adD
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp adD
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hWo
  have h0U : (0 : E) ∈ U := ⟨h0V, h0W⟩
  have hsub : U ⊆ Metric.ball 0 (2 * r) := fun _ hx => hVU hx.1
  have ad5 (y : E) (hy : y ∈ U) (v w : E) :
      gB.inner y v w = R.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) :=
    congrArg (fun H => H v w) (d7 y hy.1)
  have hchain (y : E) (hy : y ∈ Metric.ball 0 (2 * r)) :
      mfderiv (𝓡 3) (𝓡 3) f y =
        (mfderiv (𝓡 3) (𝓡 3) R.forward (e y)).comp (mfderiv (𝓡 3) (𝓡 3) e y) :=
    mfderiv_comp y (R.aa6.mdifferentiable (by simp) (e y))
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
  have yJ (m : ℕ) (hm : m ≤ 4) :
      gB.acp (DB.aaC (k := 2)
        (fun y v => gE.jd y (v 0) (v 1) -
          gB.inner y (v 0) (v 1)) m) 0 ≤ epsilon := by
    rw [wHc DB R.aCP hU
      (he.mono hsub) (fun y hy => hinv y (hsub hy)) ad5
      (contDiff_iff_contDiffAt.mpr gE.afL).contDiffOn
      (ppf R) (fun y hy v => ?_) m h0U]
    · exact (ppg R (hm.trans horder) (e 0)).le
    · rw [hW hy.2]
      change R.scale * g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y (v 0)) (mfderiv (𝓡 3) (𝓡 3) f y (v 1)) -
        gB.inner y (v 0) (v 1) = _
      rw [ad5 y hy, hchain y (hsub hy)]
      rfl
  refine ⟨?_, ?_, yJ⟩
  · intro j hj
    let k : Fin 5 := ⟨j, by omega⟩
    have hb := hbound k DB gE.jd U hU
      (contDiff_iff_contDiffAt.mpr gE.afL).contDiffOn
      epsilon R.epsilon_pos.le 0 h0U
      (fun v => by rw [hinner, real_inner_self_eq_norm_sq, one_mul])
      (fun m hm => (hbase m).trans (hB0 m (by dsimp [k] at hm; omega))) hframe
      (fun m hm => yJ m (by dsimp [k] at hm; omega))
    have heq : gE.jd =
        fun y => (gE.jd - gB.jd) y +
          gB.jd y := by
      funext y
      ext v w
      simp
    have hder : iteratedFDeriv ℝ j gE.jd 0 =
        iteratedFDeriv ℝ j (gE.jd - gB.jd) 0 +
          iteratedFDeriv ℝ j gB.jd 0 := by
      conv_lhs => rw [heq]
      exact fun_iteratedFDeriv_add_apply
        (((gE.afL 0).sub
          (gB.afL 0)).of_le (by exact_mod_cast le_top))
        ((gB.afL 0).of_le (by exact_mod_cast le_top))
    rw [hder]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (gE.jd - gB.jd) 0‖ +
          ‖iteratedFDeriv ℝ j gB.jd 0‖ := norm_add_le _ _
      _ ≤ A k * epsilon + B j := add_le_add hb (hbase j)
      _ ≤ A k + B j := by nlinarith [hA k]
      _ ≤ ∑ l : Fin 5, (A l + B l) :=
        Finset.single_le_sum (fun l _ => add_nonneg (hA l).le (hB l)) (Finset.mem_univ k)
      _ ≤ C := by dsimp [C]; linarith
  · intro v
    have h := (pph R (e 0) (mfderiv (𝓡 3) (𝓡 3) e 0 v)).1
    have heval : gE.inner 0 v v = R.scale * g.inner (f 0)
        (mfderiv (𝓡 3) (𝓡 3) R.forward (e 0) (mfderiv (𝓡 3) (𝓡 3) e 0 v))
        (mfderiv (𝓡 3) (𝓡 3) R.forward (e 0) (mfderiv (𝓡 3) (𝓡 3) e 0 v)) := by
      change gE.jd 0 v v = _
      rw [adD.self_of_nhds]
      change R.scale * g.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 v)
        (mfderiv (𝓡 3) (𝓡 3) f 0 v) = _
      rw [hchain 0 hzero]
      rfl
    rw [← ad5 0 h0U, hinner, real_inner_self_eq_norm_sq] at h
    rw [heval]
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ R.scale * g.inner (R.forward (e 0)) _ _
    nlinarith [sq_nonneg ‖v‖]
end PoincareMT.rH
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle ENNReal
namespace PoincareMT.dOi
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qs M] {g : RiemannianMetric 3 M}
omit [T3Space M] [Qs M] in
private theorem gqs {q : ℝ → M} {t : ℝ} {p : M}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) q t) (hp : q t = p) :
    deriv (fun s => extChartAt (𝓡 3) p (q s)) t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q t 1 := by
  have hc : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) (q t) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hchain := mfderiv_comp t hc hq
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun L => L (1 : ℝ)) hchain
  change (fderiv ℝ (fun s => extChartAt (𝓡 3) p (q s)) t) 1 =
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul] at hv
  have hid : ∀ v : Qf (𝓡 3) (q t),
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) (q t) v = v := by
    rw [hp]
    intro v
    rw [mfderiv_extChartAt_self]
    rfl
  rw [hid] at hv
  exact hv
theorem ttV
    (D : aO g) (F : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hinner : ∀ (x : M) (v w : Qf (𝓡 3) x),
      g.inner x v w = g.inner (F x)
        (mfderiv (𝓡 3) (𝓡 3) F x v) (mfderiv (𝓡 3) (𝓡 3) F x w))
    {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (ow : g.og γ (Ioo (-ε) (1 + ε)))
    (j6 : γ 1 = F (γ 0))
    (hpos : 0 < (g.edist (γ 0) (γ 1)).toReal)
    (acW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1))
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      g.inner (γ t) u u = 1 → g.inner (γ t) v v = 1 →
      g.inner (γ t) u v = 0 → 0 < D.oH (γ t) u v)
    (P : ℝ → Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsInvertible)
    (hP : ∀ t ∈ Ioo (-ε) (1 + ε), ∀ u,
      Qn ℝ ∞ (af5 γ (γ t) (fun s => P s u)) t ∧
      afs g γ (fun s => P s u) 1 t = 0)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      g.inner (γ t) (P t u) (P t v) = inner ℝ u v)
    (hdet : LinearMap.det (((P 1).inverse.comp
      ((mfderiv (𝓡 3) (𝓡 3) F (γ 0)).comp (P 0))).toLinearMap) < 0) :
    ¬ ∀ x : M, (g.edist (γ 0) (γ 1)).toReal ≤ (g.edist x (F x)).toReal := by
  intro hmin
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have h0 := hsub (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have h1 := hsub (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  let L := (g.edist (γ 0) (γ 1)).toReal
  have hL : 0 < L := hpos
  have hd0 := (ow.contMDiffAt h0).mdifferentiableAt (by simp)
  have em0 := (ow.aQV h0 (γ 0) (mem_extChartAt_source _)).1
  have hnorm := ow.bxn hε rfl em0 acW
  have bz3 : g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) = L := by
    have hr := congrArg ENNReal.toReal hnorm
    rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0) _ from
      Real.sqrt_nonneg _), gqs hd0 rfl] at hr
    exact hr
  obtain ⟨C, hC⟩ := ow.bxo (by linarith)
  have hCL : (C : ℝ) = L := (hC 0 h0).symm.trans bz3
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = L :=
    (hC t (hsub ht)).trans hCL
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 ≠ 0 := by
    intro hz
    have hh := oM t ht
    simp only [RiemannianMetric.cV, hz, map_zero, Real.sqrt_zero] at hh
    exact hL.ne' hh.symm
  have aev := g.ttW F hinner hε
    ow rfl j6 (by simpa only [← j6] using hpos)
    (by simpa only [← j6] using hmin) (by simpa only [← j6] using acW)
  obtain ⟨w, _, hmatch, aaL⟩ := ttP
    zero_lt_one isOpen_Ioo ow hsub P hi (fun t ht => hP t (hsub ht)) hp F j6
    (fun u v => (hinner (γ 0) u v).symm) aev (hne 0 (by simp)) hdet
  let V := fun t => P t w
  have hV : ∀ t ∈ Ioo (-ε) (1 + ε),
      Qn ℝ ∞ (af5 γ (γ t) V) t := fun t ht => (hP t ht w).1
  have hind : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![V t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1] := by
    intro t ht
    apply linearIndependent_fin2.mpr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hne t ht, ?_⟩
    intro r hr
    have hh := congrArg (fun z => g.inner (γ t) z (V t)) hr
    have horth : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) (V t) = 0 :=
      (aaL t ht).2.2.2
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero] at hh
    exact (g.pos (γ t) (V t) (aaL t ht).2.2.1).ne' hh.symm
  obtain ⟨δ, hδ, _, η₀, hη₀, dlu, epg⟩ :=
    g.enw (γ 0) (V 0)
  let η₁ := F ∘ η₀
  have hη₁ : g.og η₁ (Ioo (-δ) δ) :=
    hη₀.gly isOpen_univ F.contMDiff.contMDiffOn
      (fun x _ u v => hinner x u v) (fun _ _ => mem_univ _)
  have dyW : η₁ 0 = γ 1 := by simp [η₁, dlu, j6]
  have obg := (hη₀.contMDiffAt (show (0 : ℝ) ∈ Ioo (-δ) δ by
    constructor <;> linarith)).mdifferentiableAt (by simp)
  have ttX := (hη₁.contMDiffAt (show (0 : ℝ) ∈ Ioo (-δ) δ by
    constructor <;> linarith)).mdifferentiableAt (by simp)
  have ttY : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η₀ 0 1 = V 0 :=
    (gqs obg dlu).symm.trans epg.deriv
  have ttZ : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η₁ 0 1 = V 1 := by
    have hh := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp 0 (F.mdifferentiable (by simp) (η₀ 0)) obg)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η₁ 0 1 =
      mfderiv (𝓡 3) (𝓡 3) F (η₀ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η₀ 0 1) at hh
    rw [ttY, dlu] at hh
    exact hh.trans hmatch.symm
  have fG5 : Qq (fun s => extChartAt (𝓡 3) (γ 1) (η₁ s)) (V 1) 0 := by
    have hd := (hη₁.aQV (show (0 : ℝ) ∈ Ioo (-δ) δ by
      constructor <;> linarith) (γ 1) (by simp [dyW])).1
    rw [gqs ttX dyW, ttZ] at hd
    exact hd
  apply tt0 D zero_lt_one isOpen_Ioo hsub ow hV
    hsec (fun t ht => (aaL t ht).2.1) hind hδ hδ hη₀ hη₁ dlu dyW
    epg fG5 hL oM
  apply Eventually.of_forall
  intro s
  simp only [sub_zero, one_mul]
  change ENNReal.ofReal L ≤ g.edist (η₀ s) (F (η₀ s))
  rw [ENNReal.ofReal_le_iff_le_toReal (g.edist_ne_top _ _)]
  exact hmin (η₀ s)
end PoincareMT.dOi
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
set_option linter.unusedVariables false in
theorem tuJ
    {n : ℕ} {M : Type*} [Qc M]
    [Qr M] [BorelSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hn : 1 ≤ n) (hcomplete : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x (u v : Qf (𝓡 n) x),
      0 ≤ D.oH x u v ∧ D.oH x u v ≤ K) :
    ∃ v : ℝ, 0 < v ∧ ∀ x : M,
      ENNReal.ofReal v ≤ g.e6 (g.ball x 1) := by
  clear hn
  have hnonneg : D.ahW := by
    intro x u v
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [D.g7z]
    apply mul_nonneg (hsec x u v).1
    change 0 ≤ inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2
    simpa only [pow_two] using sub_nonneg.mpr (real_inner_mul_inner_self_le u v)
  have habs (x : M) (u v : Qf (𝓡 n) x) :
      |D.oH x u v| ≤ K := by
    rw [abs_of_nonneg (hsec x u v).1]
    exact (hsec x u v).2
  let K' := 4 * (n : ℝ) ^ 2 * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have kq (x : M) : D.iQ x ≤ K' :=
    D.kO2 x hK (habs x)
  let C := Poincare.ODE.Jacobi.a5b K' / 2
  have hC : 0 < C := half_pos (Poincare.ODE.Jacobi.eKy K')
  have hCK : 2 * C ≤ Poincare.ODE.Jacobi.a5b K' := by
    dsimp [C]
    linarith
  obtain ⟨ρ, hρ, hinj⟩ :=
    g.sC5 D hcomplete
      hnonneg hK' kq hC hCK
  exact g.tuI D hcomplete
    hK hC.le hρ habs hinj
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem txI
    {m : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin (m + 1))) M] [Qh (𝓡 (m + 1)) ∞ M]
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M} {R : ℝ} (hR : 0 < R)
    (he : Qi (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R, g.og (fun s : ℝ => e (s • v))
      {s | s • v ∈ Metric.ball 0 R})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (hi : ∀ v ∈ Metric.ball 0 R,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v))
    (hρ : ∀ v ∈ Metric.ball 0 R, g.zR e v = 1)
    (m5 : ∀ v : Qf (𝓡 (m + 1)) (e 0), 0 ≤ D.e4 (e 0) v v) :
    D.aF (e 0) = 0 := by
  have hunit := g.txE D hm
    Metric.isOpen_ball (Metric.mem_ball_self hR) he ow d7
    (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) hi)
    (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) hρ) m5
  have hsurj : Function.Surjective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0) := by
    let f : Qa ℝ (Fin (m + 1)) →ₗ[ℝ] Qa ℝ (Fin (m + 1)) :=
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0).toLinearMap
    exact LinearMap.surjective_of_injective (f := f) (hi 0 (Metric.mem_ball_self hR))
  have jg (c : ℝ) (v : Qf (𝓡 (m + 1)) (e 0)) :
      D.e4 (e 0) (c • v) (c • v) = c ^ 2 * D.e4 (e 0) v v := by
    unfold aO.e4
    simp_rw [← D.bEt]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hall (v : Qf (𝓡 (m + 1)) (e 0)) : D.e4 (e 0) v v = 0 := by
    obtain ⟨u, rfl⟩ := hsurj v
    by_cases hu : u = 0
    · subst u
      simpa only [map_zero, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] using jg 0 0
    · have H := hunit (‖u‖⁻¹ • u) (norm_smul_inv_norm hu)
      rw [map_smul, jg] at H
      exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hu)))
  unfold aO.aF
  simp only [hall, Finset.sum_const_zero]
theorem txJ
    {n : ℕ} {M : Type*} [Qc M]
    [Qr M] [BorelSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hn : 2 ≤ n) (hc : mC g)
    (yZ : ∀ x : M, D.aaO x)
    (p : M)
    (z9 : Tendsto
      (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      atTop (𝓝 (axf n))) :
    ∀ (x : M) (u v w z : Qf (𝓡 n) x),
      D.jW x u v w z = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    have m5 (x : M) (v : Qf (𝓡 (m + 1)) x) : 0 ≤ D.e4 x v v :=
      D.kVi x (yZ x) v
    have ahJ := g.txH
      D (by omega : 1 ≤ m + 1) hc m5 p z9
    intro x u v w z
    obtain ⟨R, hR, e, he0, he, d7, ow, hi, hinj, himage⟩ :=
      g.txF hc x
    have hρ := g.txK D hm hR he ow
      d7 hi hinj (by simpa only [he0] using himage R hR le_rfl) m5
      (ahJ (e 0) hR)
    have hscalar := txI g D hm hR he ow
      d7 hi hρ (m5 (e 0))
    rw [he0] at hscalar
    exact D.txA
      x (yZ x) hscalar u v w z
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qr M] [BorelSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qs M] {g : RiemannianMetric n M}
theorem tlB
    (D : aO g) (hn : 0 < n) (hc : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (hΩ : ∀ j, IsOpen (Ω j)) (amW : Monotone Ω)
    (hcover : (⋃ j, Ω j) = univ) {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
    (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ j t, 0 < t → ∀ x, (g.edist O x).toReal ≤ R → ∀ y,
      K j t x y ≤ Real.exp (2 * (n : ℝ) * Real.log 2 + C * t +
        (2 * R) ^ 2 / (2 * t)) / g.e6.real (g.ball O 1) := by
  obtain ⟨C, hC, hbound⟩ :=
    D.tlC hn hc hk m5 O hR
  have hD3 := g.aEl hc O (15 * R)
  obtain ⟨N, hN⟩ := hD3.elim_directed_cover Ω hΩ (by rw [hcover]; exact subset_univ _)
      (fun i j => ⟨max i j, amW (le_max_left _ _), amW (le_max_right _ _)⟩)
  have an4 : {z | (g.edist O z).toReal ≤ 15 * R} ⊆ Ω N := by
    intro z hz
    apply hN
    change g.edist O z ≤ ENNReal.ofReal (15 * R)
    calc
      g.edist O z = ENNReal.ofReal (g.edist O z).toReal :=
        (ENNReal.ofReal_toReal (g.edist_ne_top O z)).symm
      _ ≤ ENNReal.ofReal (15 * R) := ENNReal.ofReal_le_ofReal hz
  refine ⟨C, hC, ?_⟩
  intro j t ht x hx y
  exact (hmono t ht x y (le_max_left j N)).trans
    (hbound (Ω (max j N)) (hΩ _) (an4.trans (amW (le_max_right j N)))
      (K (max j N)) (hK _) t ht x hx y)
theorem hy9
    (D : aO g) (hn : 0 < n) (hc : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (hΩ : ∀ j, IsOpen (Ω j)) (amW : Monotone Ω)
    (hcover : (⋃ j, Ω j) = univ) {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
    {t : ℝ} (ht : 0 < t) (x y : M) :
    BddAbove (range (fun j => K j t x y)) := by
  obtain ⟨C, _, hbound⟩ := D.tlB
    hn hc hk m5 hΩ amW hcover hK hmono x (R := 1) le_rfl
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hx : (g.edist x x).toReal ≤ 1 := by
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero]
    norm_num
  refine ⟨Real.exp (2 * (n : ℝ) * Real.log 2 + C * t + (2 * 1) ^ 2 / (2 * t)) /
    g.e6.real (g.ball x 1), ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hbound j t ht x hx y
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aO.b40
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qr M] [BorelSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
  {Ω : ℕ → Set M} {K : ℕ → ℝ → M → M → ℝ}
  (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
  (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
  (hbdd : ∀ t, 0 < t → ∀ x y, BddAbove (range (fun j => K j t x y)))
include hK hmono hbdd
theorem tlw (B : Set M) {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun j => ∫ y in B, K j t x y ∂g.e6) atTop
      (𝓝 (∫ y in B, aDy K t x y ∂g.e6)) := by
  exact integral_tendsto_of_tendsto_of_monotone
    (fun j => ((hK j).fbR ht x).integrableOn)
    ((mass hK hmono hbdd ht x).1.integrableOn)
    (ae_of_all _ (hmono t ht x))
    (ae_of_all _ (fun y => eo0 hmono hbdd ht x y))
theorem tlx
    [Qs M] {A B : Set M} (hA : g.e6 A < ⊤)
    (hB : g.e6 B < ⊤)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z => ∫ w in B, aDy K t z w
      ∂g.e6) A g.e6 ∧
    Tendsto (fun j => ∫ z in A, ∫ w in B, K j t z w
      ∂g.e6 ∂g.e6) atTop
      (𝓝 (∫ z in A, ∫ w in B, aDy K t z w
        ∂g.e6 ∂g.e6)) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let : IsFiniteMeasure (g.e6.restrict B) := ⟨by simpa using hB⟩
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun z => ∫ w in B, K j t z w ∂g.e6) (g.e6.restrict A) := by
    have hc0 := (hK j).continuous.comp
      ((continuous_fst.prodMk continuous_snd).prodMk (continuous_const (y := ⟨t, ht⟩)))
    have hc : Qm (fun p : M × M => K j t p.1 p.2) := by
      apply hc0.congr
      intro p
      rfl
    exact hc.measurable.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hl (z : M) := tlw hK hmono hbdd B ht z
  have hUm : AEStronglyMeasurable
      (fun z => ∫ w in B, aDy K t z w ∂g.e6)
      (g.e6.restrict A) :=
    aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all _ hl)
  have hbound (j : ℕ) (z : M) : ‖∫ w in B, K j t z w ∂g.e6‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg ((hK j).nonneg t ht z))]
    exact (setIntegral_le_integral ((hK j).fbR ht z)
      (ae_of_all _ ((hK j).nonneg t ht z))).trans ((hK j).jmZ ht z)
  have djC (z : M) :
      ‖∫ w in B, aDy K t z w ∂g.e6‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (nonneg hK hbdd ht z))]
    exact (setIntegral_le_integral (mass hK hmono hbdd ht z).1
      (ae_of_all _ (nonneg hK hbdd ht z))).trans (mass hK hmono hbdd ht z).2
  have hconst : IntegrableOn (fun _ : M => (1 : ℝ)) A g.e6 :=
    integrableOn_const hA.ne
  exact ⟨hconst.mono' hUm (ae_of_all _ djC),
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm hconst
      (fun j => ae_of_all _ (hbound j)) (ae_of_all _ hl)⟩
theorem tly
    [Qs M] {A B : Set M} (hA : g.e6 A < ⊤)
    (hB : g.e6 B < ⊤)
    {t C : ℝ} (ht : 0 < t)
    (hbound : ∀ j, (∫ z in A, ∫ w in B, K j t z w
      ∂g.e6 ∂g.e6) ≤ C) :
    (∫ z in A, ∫ w in B, aDy K t z w
      ∂g.e6 ∂g.e6) ≤ C := by
  exact le_of_tendsto' (tlx
    hK hmono hbdd hA hB ht).2 hbound
end PoincareMT.aO.b40
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
section sQA
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem sQB
    {g : RiemannianMetric n V} (D : _root_.PoincareMT.aO g)
    (A : V → V →L[ℝ] V →L[ℝ] ℝ) (hA : Qm A)
    (hsym : ∀ x v w, A x v w = A x w v) {L κ p : ℝ}
    (hell : ∀ x v, g.inner x v v ≤ A x v v ∧ A x v v ≤ L * g.inner x v v)
    {O : Set V} {f η : V → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (hp : 1 ≤ p) (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) (hηO : tsupport η ⊆ O)
    (aaj : ∀ φ : V → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
      Ql φ → tsupport φ ⊆ O → (∀ x, 0 ≤ φ x) →
      (∫ x, A x (D.gradient f x) (D.gradient φ x) ∂g.e6) ≤
        κ * ∫ x, f x * φ x ∂g.e6) :
    (∫ x, g.inner x (D.gradient (fun y => η y * f y ^ p) x)
        (D.gradient (fun y => η y * f y ^ p) x) ∂g.e6) ≤
      p * κ * (∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6) +
        L * (∫ x, (f x ^ p) ^ 2 *
          g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) := by
  let W : V → ℝ := fun x => η x * f x ^ p
  let φ : V → ℝ := fun x => (η x * η x) * f x ^ (2 * p - 1)
  have hfp := aO.d3P hf hpos p
  have hfq := aO.d3P hf hpos (2 * p - 1)
  have hW : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ W := hη.mul hfp
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := (hη.mul hη).mul hfq
  have hWc : Ql W := hηc.mul_right
  have hφc : Ql φ := hηc.mul_right.mul_right
  have nVn {U : V → ℝ} (hU : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ U) :
      Qm (D.gradient U) :=
    (contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hU)).continuous
  have hpair : Integrable (fun x => A x (D.gradient f x) (D.gradient φ x))
      g.e6 := by
    apply ((hA.clm_apply (nVn hf)).clm_apply (nVn hφ)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro x hx
    by_contra hx'
    exact hx (by
      change A x (D.gradient f x) (D.gradient φ x) = 0
      rw [D.bVB hx', map_zero])
  have j8 : Integrable (fun x => (f x ^ p) ^ 2 *
      g.inner x (D.gradient η x) (D.gradient η x)) g.e6 :=
    ((hfp.pow 2).continuous.mul (D.bsj hη hη)).integrable_of_hasCompactSupport
      (D.cXZ hηc η).mul_left
  have hpoint (x : V) :
      g.inner x (D.gradient W x) (D.gradient W x) ≤
      p * A x (D.gradient f x) (D.gradient φ x) +
        L * ((f x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)) := by
    have hηd := (hη x).mdifferentiableAt (by simp)
    have hpd := (hfp x).mdifferentiableAt (by simp)
    have hqd := (hfq x).mdifferentiableAt (by simp)
    have sQD : D.gradient W x = η x • ((p * f x ^ (p - 1)) • D.gradient f x) +
        f x ^ p • D.gradient η x := by
      rw [show W = (fun y => η y * f y ^ p) from rfl,
        D.biq hηd hpd, D.faD hf hpos]
    have g9s : D.gradient φ x =
        (η x * η x) • (((2 * p - 1) * f x ^ (2 * p - 1 - 1)) • D.gradient f x) +
        f x ^ (2 * p - 1) • (η x • D.gradient η x + η x • D.gradient η x) := by
      have sQE : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => η y * η y) x := hηd.mul hηd
      rw [show φ = (fun y => (η y * η y) * f y ^ (2 * p - 1)) from rfl,
        D.biq sQE hqd, D.biq hηd hηd,
        D.faD hf hpos]
    have hp1 : f x ^ p = f x * f x ^ (p - 1) := by
      calc
        _ = f x ^ (1 + (p - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add (hpos x), Real.rpow_one]
    have hp2 : f x ^ (2 * p - 1 - 1) = (f x ^ (p - 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x).le]
      congr 1
      ring
    have hp3 : f x ^ (2 * p - 1) = f x * (f x ^ (p - 1)) ^ 2 := by
      rw [← hp2]
      calc
        _ = f x ^ (1 + (2 * p - 1 - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add (hpos x), Real.rpow_one]
    have hnonneg : 0 ≤ A x (D.gradient f x) (D.gradient f x) := by
      apply le_trans _ (hell x _).1
      by_cases hz : D.gradient f x = 0
      · simp [hz]
      · exact (g.pos x _ hz).le
    have hid : A x (D.gradient W x) (D.gradient W x) =
        p * A x (D.gradient f x) (D.gradient φ x) +
        (f x ^ p) ^ 2 * A x (D.gradient η x) (D.gradient η x) -
        p * (p - 1) * (η x * f x ^ (p - 1)) ^ 2 *
          A x (D.gradient f x) (D.gradient f x) := by
      rw [sQD, g9s, hp1, hp2, hp3]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hsym x (D.gradient η x) (D.gradient f x)]
      ring
    have hbad : 0 ≤ p * (p - 1) * (η x * f x ^ (p - 1)) ^ 2 *
        A x (D.gradient f x) (D.gradient f x) := by
      have hp0 : 0 ≤ p := le_trans (by norm_num) hp
      exact mul_nonneg (mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp)) (sq_nonneg _)) hnonneg
    have g9t := mul_le_mul_of_nonneg_left (hell x (D.gradient η x)).2 (sq_nonneg (f x ^ p))
    have jG := (hell x (D.gradient W x)).1
    rw [hid] at jG
    nlinarith only [jG, hbad, g9t]
  have hwi := aaj φ hφ hφc
    (by
      apply subset_trans _ hηO
      apply closure_mono
      intro x hx
      by_contra hx'
      have hηx : η x = 0 := by simpa only [Function.mem_support, not_not] using hx'
      exact hx (by simp [φ, hηx]))
    (fun x => mul_nonneg (mul_self_nonneg _) (Real.rpow_pos_of_pos (hpos x) _).le)
  have al5 : (∫ x, f x * φ x ∂g.e6) =
      ∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards with x
    have he : f x * f x ^ (2 * p - 1) = (f x ^ p) ^ 2 := by
      calc
        _ = f x ^ (1 + (2 * p - 1)) := by rw [Real.rpow_add (hpos x), Real.rpow_one]
        _ = f x ^ (p * 2) := by congr 1; ring
        _ = _ := by rw [Real.rpow_mul (hpos x).le, Real.rpow_two]
    dsimp only [φ]
    nlinarith only [he]
  rw [al5] at hwi
  have hi := integral_mono (D.c66 hW hW hWc)
    ((hpair.const_mul p).add (j8.const_mul L)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hpair.const_mul p) (j8.const_mul L), integral_const_mul,
    integral_const_mul] at hi
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have h := mul_le_mul_of_nonneg_left hwi hp0
  change (∫ x, g.inner x (D.gradient W x) (D.gradient W x) ∂g.e6) ≤ _
  linarith only [hi, h]
end sQA
theorem sQF :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2),
      ∀ A : aW → aW →L[ℝ] aW →L[ℝ] ℝ,
        Qm A → (∀ x v w, A x v w = A x w v) →
        (∀ x v, ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ 2 * ‖v‖ ^ 2) →
        ∀ f : aW → ℝ, Qo ℝ ∞ f → (∀ x, 0 < f x) →
        (∀ φ : aW → ℝ, Qo ℝ ∞ φ → Ql φ →
          tsupport φ ⊆ Metric.ball 0 r → (∀ x, 0 ≤ φ x) →
          (∫ x, A x (D.gradient f x) (D.gradient φ x)
            ∂(RiemannianMetric.aFI 2).e6) ≤
          (1 / r ^ 2) * ∫ x, f x * φ x
            ∂(RiemannianMetric.aFI 2).e6) →
        f 0 ≤ (C / r) *
          (eLpNorm f 2 (volume.restrict (Metric.closedBall 0 (r / 2)))).toReal := by
  obtain ⟨C, hC, aJx⟩ := atf.kMt
    (n := 2) (by norm_num) (a := 1) (b := 1) (P := 2) (Λ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun r hr hr1 D A hA hsym hell f hf hpos aaj => ?_⟩
  let g := RiemannianMetric.aFI 2
  have hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have jii (x v : aW) : g.inner x v v ≤ A x v v ∧
      A x v v ≤ 2 * g.inner x v v := by
    simpa only [g, RiemannianMetric.a8E, real_inner_self_eq_norm_sq]
      using hell x v
  have he (p : ℝ) (hp : 1 ≤ p) (η : aW → ℝ)
      (hη : Qo ℝ ∞ η) (hηc : Ql η)
      (hηs : tsupport η ⊆ Metric.ball 0 r) :
      (∫ x, g.inner x (D.gradient (fun y => η y * f y ^ p) x)
        (D.gradient (fun y => η y * f y ^ p) x) ∂g.e6) ≤
      2 * p ^ 2 * ((1 / r ^ 2) * (∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6) +
        ∫ x, (f x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) := by
    have h := sQB D A hA hsym jii hfs hpos hp
      (contMDiff_iff_contDiff.mpr hη) hηc hηs
      (fun φ hφ hφc hφs hφp => aaj φ (contMDiff_iff_contDiff.mp hφ) hφc hφs hφp)
    have hm : 0 ≤ ∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6 :=
      integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hc : 0 ≤ ∫ x, (f x ^ p) ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 :=
      integral_nonneg fun _ => by
        rw [RiemannianMetric.a8E, real_inner_self_eq_norm_sq]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hκ : 0 ≤ 1 / r ^ 2 := by positivity
    have hpm := mul_le_mul_of_nonneg_right (show p ≤ 2 * p ^ 2 by nlinarith)
      (mul_nonneg hκ hm)
    have hpc := mul_le_mul_of_nonneg_right (show 1 ≤ p ^ 2 by nlinarith)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)
    nlinarith only [h, hpm, hpc]
  have hm := aJx r hr hr1 g D (fun x _ v => by
      change 1 * ‖v‖ ^ 2 ≤ inner ℝ v v ∧ inner ℝ v v ≤ 1 * ‖v‖ ^ 2
      simp only [real_inner_self_eq_norm_sq, one_mul, le_refl, and_self])
    0 (Metric.closedBall_subset_ball (by linarith)) f hf hpos he
  norm_num only [Nat.cast_ofNat, neg_div, neg_neg, div_self (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_neg_one] at hm
  simpa only [div_eq_mul_inv] using hm
private theorem nVo
    (D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2)) (f : aW → ℝ)
    (p x : aW) : D.gradient (fun y => f (p + y)) x = D.gradient f (p + x) := by
  unfold aO.gradient
  simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  change (innerSL ℝ).inverse (fderiv ℝ (fun y => f (p + y)) x) =
    (innerSL ℝ).inverse (fderiv ℝ f (p + x))
  rw [fderiv_comp_add_left]
theorem sQG :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : aW) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2),
      ∀ A : aW → aW →L[ℝ] aW →L[ℝ] ℝ,
        Qm A → (∀ x v w, A x v w = A x w v) →
        (∀ x v, ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ 2 * ‖v‖ ^ 2) →
        ∀ f : aW → ℝ, Qo ℝ ∞ f → (∀ x, 0 < f x) →
        (∀ φ : aW → ℝ, Qo ℝ ∞ φ → Ql φ →
          tsupport φ ⊆ Metric.ball p r → (∀ x, 0 ≤ φ x) →
          (∫ x, A x (D.gradient f x) (D.gradient φ x)) ≤
            (1 / r ^ 2) * ∫ x, f x * φ x) →
        r ^ 2 * (f p) ^ 2 ≤ C ^ 2 * ∫ x in Metric.closedBall p (r / 2), (f x) ^ 2 := by
  obtain ⟨C, hC, aJx⟩ := sQF
  refine ⟨C, hC, fun p r hr hr1 D A hA hsym hell f hf hpos aaj => ?_⟩
  let v : aW → ℝ := fun x => f (p + x)
  have hv : Qo ℝ ∞ v := hf.comp (contDiff_const.add contDiff_id)
  have hm := aJx r hr hr1 D (fun x => A (p + x))
    (hA.comp (continuous_const.add continuous_id)) (fun x => hsym (p + x))
    (fun x => hell (p + x)) v hv (fun x => hpos (p + x)) (by
      intro φ hφ hφc hφs hφp
      let ψ : aW → ℝ := fun x => φ (-p + x)
      have hψc : Ql ψ := hφc.comp_homeomorph (Homeomorph.addLeft (-p))
      have hψs : tsupport ψ ⊆ Metric.ball p r := by
        change tsupport (φ ∘ (Homeomorph.addLeft (-p))) ⊆ _
        rw [tsupport_comp_eq_preimage]
        intro x hx
        have hx' := hφs hx
        change -p + x ∈ Metric.ball 0 r at hx'
        simpa only [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero,
          add_comm] using hx'
      have h := aaj ψ (hφ.comp (contDiff_const.add contDiff_id)) hψc hψs
        (fun x => hφp (-p + x))
      rw [← integral_add_left_eq_self (fun x => A x (D.gradient f x) (D.gradient ψ x)) p,
        ← integral_add_left_eq_self (fun x => f x * ψ x) p] at h
      have hcancel : ∀ x : aW, -p + (p + x) = x := by intro x; abel
      have oR (x : aW) : D.gradient φ (-p + (p + x)) = D.gradient φ x := by
        congr 1; exact hcancel x
      simp only [ψ, nVo, hcancel] at h
      simpa only [RiemannianMetric.d3F, v,
        nVo, oR] using h)
  have hm' : f p ≤ (C / r) *
      (eLpNorm v 2 (volume.restrict (Metric.closedBall 0 (r / 2)))).toReal := by
    simpa only [v, add_zero] using hm
  have hs := mul_self_le_mul_self (hpos p).le hm'
  rw [← pow_two, ← pow_two, mul_pow, div_pow,
    Poincare.Analysis.Sobolev.cYk
      (atf.g9u hv.continuous 0 (r / 2) 2),
    show (∫ x in Metric.closedBall 0 (r / 2), (v x) ^ 2) =
      ∫ x in Metric.closedBall p (r / 2), (f x) ^ 2 from
        nVk (fun x => (f x) ^ 2) p (r / 2)] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
  convert! hmul using 1
  field_simp
theorem sQH :
    ∃ B : ℝ, 0 < B ∧ ∀ (K L R : ℝ), 0 ≤ K → 0 ≤ L → 0 < R → R ≤ 1 →
      ∀ D : _root_.PoincareMT.aO (RiemannianMetric.aFI 2),
      ∀ A : aW → aW →L[ℝ] aW →L[ℝ] ℝ,
      Qm A → (∀ x v w, A x v w = A x w v) →
      (∀ x v, ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ 2 * ‖v‖ ^ 2) →
      ∀ u : aW → ℝ, Qo ℝ ∞ u → (∀ x, 0 < u x) →
      (∀ φ : aW → ℝ, Qo ℝ ∞ φ → Ql φ →
        tsupport φ ⊆ Metric.ball 0 R → (∀ x, 0 ≤ φ x) →
        (∫ x, A x (D.gradient u x) (D.gradient φ x)) ≤
          K * (∫ x, (u x) ^ 2 * φ x) + L * (∫ x, u x * φ x)) →
      B * K * (∫ x in Metric.closedBall 0 R, u x) ≤ 1 →
      R ^ 2 * u 0 ≤ B * (1 + L) * (∫ x in Metric.closedBall 0 R, u x) := by
  obtain ⟨C, hC, aJx⟩ := sQG
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨32 * C ^ 2, by positivity,
    fun K L R hK hL hR hR1 D A hA hsym hell u hu hpos hw cQ => ?_⟩
  let E : ℝ := ∫ x in Metric.closedBall 0 R, u x
  obtain ⟨p, s, hs, hsR, hup, hsub, hcenter, hbound⟩ := sO9 hR
    hu.continuous.continuousOn (fun x _ => (hpos x).le) (hpos 0)
  let B : ℝ := 1 + (4 * K * u p + L) * s ^ 2
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hroot : 1 ≤ Real.sqrt B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  have sQI : 0 < Real.sqrt B := lt_of_lt_of_le zero_lt_one hroot
  let r := s / Real.sqrt B
  have hr : 0 < r := div_pos hs sQI
  have hrs : r ≤ s := div_le_self hs.le hroot
  have bOk : r ^ 2 = s ^ 2 / B := by dsimp only [r]; rw [div_pow, Real.sq_sqrt hBp.le]
  have jg : 4 * K * u p + L ≤ 1 / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [bOk, ← mul_div_assoc]; apply (div_le_iff₀ hBp).mpr
    dsimp only [B]; linarith
  have hball : Metric.closedBall p r ⊆ Metric.closedBall p s :=
    Metric.closedBall_subset_closedBall hrs
  have hm := aJx p r hr (by linarith) D A hA hsym hell u hu hpos (by
    intro φ hφ hφc hφs hφp
    have hsu : tsupport φ ⊆ Metric.ball 0 R :=
      hφs.trans (Metric.ball_subset_closedBall.trans (hball.trans hsub))
    have hi := hw φ hφ hφc hsu hφp
    have hi1 := ((hu.continuous.pow 2).mul hφ.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφc.mul_left
    have hi2 := (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφc.mul_left
    rw [← integral_const_mul, ← integral_const_mul] at hi
    erw [← integral_add (hi1.const_mul K) (hi2.const_mul L)] at hi
    rw [← integral_const_mul]
    apply hi.trans (integral_mono ((hi1.const_mul K).add (hi2.const_mul L))
      (hi2.const_mul (1 / r ^ 2)) ?_)
    intro x
    change K * ((u x) ^ 2 * φ x) + L * (u x * φ x) ≤ (1 / r ^ 2) * (u x * φ x)
    by_cases hx : x ∈ tsupport φ
    · have hux := hbound x (hball (Metric.ball_subset_closedBall (hφs hx)))
      have hk : K * u x + L ≤ 1 / r ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hux hK, jg]
      have hh := mul_le_mul_of_nonneg_right hk (mul_nonneg (hpos x).le (hφp x))
      nlinarith only [hh]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, add_zero, le_refl])
  have kF : Metric.closedBall p (r/2) ⊆ Metric.closedBall p s :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hiu := hu.continuous.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall p (r/2))
  have sQJ := (hu.continuous.pow 2).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall p (r/2))
  have hie := hu.continuous.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 R)
  have al5 : (∫ x in Metric.closedBall p (r/2), u x) ≤ E :=
    setIntegral_mono_set hie (Eventually.of_forall fun x => (hpos x).le)
      (Eventually.of_forall fun _ hx => Metric.ball_subset_closedBall (hsub (kF hx)))
  have he : (∫ x in Metric.closedBall p (r/2), (u x) ^ 2) ≤ 4 * u p * E := by
    calc
      _ ≤ ∫ x in Metric.closedBall p (r/2), (4 * u p) * u x := by
        apply integral_mono_ae sQJ (hiu.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        change (u x) ^ 2 ≤ (4 * u p) * u x
        nlinarith only [mul_le_mul_of_nonneg_right (hbound x (kF hx)) (hpos x).le]
      _ = (4 * u p) * (∫ x in Metric.closedBall p (r/2), u x) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left al5 (by positivity)
  have hsq := hm.trans (mul_le_mul_of_nonneg_left he (sq_nonneg C))
  have hpoint : r ^ 2 * u p ≤ 4 * C ^ 2 * E := by
    apply (mul_le_mul_iff_right₀ hup).mp; nlinarith only [hsq]
  have hT : s ^ 2 * u p ≤ (4 * C ^ 2 * E) * B := by
    apply (div_le_iff₀ hBp).mp; simpa only [bOk, div_mul_eq_mul_div] using hpoint
  have hsm := mul_le_mul_of_nonneg_right cQ (mul_nonneg (sq_nonneg s) hup.le)
  change (32 * C ^ 2 * K * E) * (s ^ 2 * u p) ≤ 1 * (s ^ 2 * u p) at hsm
  have hE : 0 ≤ E := integral_nonneg fun x => (hpos x).le
  have hs1 : s ^ 2 ≤ 1 := by nlinarith only [hs, hsR, hR1]
  have hLE := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ C ^ 2 * L * E)
  change R ^ 2 * u 0 ≤ 32 * C ^ 2 * (1 + L) * E
  dsimp only [B] at hT
  nlinarith only [hcenter, hT, hsm, hLE]
end PoincareMT.q6
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M] [T3Space M]
  [ConnectedSpace M] [Qe (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M]
theorem sDP
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p})
    (aaW : ∃ r : ℝ, 0 < r ∧
      Nonempty (aZ ≃ₜ {y : M // (g.edist p y).toReal = r})) :
    Nonempty (bpZ g p) := by
  let := g.toMetricSpace
  obtain ⟨r, hr, ⟨S⟩⟩ := aaW
  obtain ⟨_, _, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, hzero, _, hadd, hs,
    hfix, hmono, hsurj⟩ :=
    g.sDM D hc hsec oW
  obtain ⟨F, hF⟩ := Poincare.Topology.sDQ
    Φ hs.continuous hzero hadd p hfix (fun y => (g.edist p y).toReal)
    (g.aSv p) (dist_self p)
    (fun y hyp => dist_pos.mpr (Ne.symm hyp)) hmono hsurj hr
  let G : (aZ × Ioi (0 : ℝ)) ≃ₜ {y : M // y ≠ p} :=
    (S.prodCongr Real.expOrderIso.toHomeomorph.symm).trans F
  have hG (θ : aZ) (t : Ioi (0 : ℝ)) :
      (G (θ, t)).val = Φ (Real.expOrderIso.symm t) (S θ).val :=
    hF (S θ, Real.expOrderIso.symm t)
  have aHg (θ : aZ) : (S θ).val ≠ p := by
    intro heq
    have h := (S θ).property
    rw [heq] at h
    change dist p p = r at h
    rw [dist_self] at h
    exact hr.ne' h.symm
  refine ⟨bpZ.sDJ G ?_ ?_⟩
  · intro θ s t hst
    change (g.edist p (G (θ, s)).val).toReal < (g.edist p (G (θ, t)).val).toReal
    rw [hG, hG]
    exact hmono (S θ).val (aHg θ) (Real.expOrderIso.symm.strictMono hst)
  · intro θ s agR
    obtain ⟨t, ht⟩ := hsurj (S θ).val (aHg θ) s agR
    refine ⟨Real.expOrderIso t, ?_⟩
    change (g.edist p (G (θ, Real.expOrderIso t)).val).toReal = s
    rw [hG, Real.expOrderIso.symm_apply_apply]
    exact ht
theorem sCZ
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p}) :
    Nonempty (bpZ g p) :=
  g.sDP D hc hsec oW
    (g.sDR p)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem toReal_edist_endpoint_le_of_speed_le
    (g : RiemannianMetric n M) {q : ℝ → M} {I : Set ℝ} {C ρ t : ℝ}
    (hI : IsOpen I) (hq : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hsub : Icc (0 : ℝ) 1 ⊆ I)
    (hC : 0 < C) (hρC : ρ ≤ C)
    (oM : ∀ s ∈ Icc (0 : ℝ) 1,
      g.cV (q s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) ≤ C)
    (ht : t ∈ Icc (1 - ρ / C) 1) :
    (g.edist (q t) (q 1)).toReal ≤ ρ := by
  have hleft : 0 ≤ 1 - ρ / C := sub_nonneg.mpr ((div_le_one hC).mpr hρC)
  have acW : Icc t 1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hleft.trans ht.1) le_rfl
  have hd := g.em5 hI hq ht.2 (acW.trans hsub)
    (fun s hs => oM s (acW hs))
  have hr : C * (1 - t) ≤ ρ := by
    have h := (le_div_iff₀ hC).mp (show 1 - t ≤ ρ / C by linarith [ht.1])
    nlinarith
  have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (sub_nonneg.mpr ht.2))] at hd'
  exact hd'.trans hr
end PoincareMT.RiemannianMetric
namespace PoincareMT.Conjugate
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sEl
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qf (𝓡 n) (q t)} {a b C κ ρ : ℝ}
    (ha : a < 0) (hb : 1 < b) (hρ : 0 ≤ ρ) (hρC : ρ ≤ C)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qn ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (hsec : D.ahW)
    (hball : ∀ y, (g.edist y (q 1)).toReal ≤ ρ → ∀ u v,
      κ * (g.inner y u u * g.inner y v v - (g.inner y u v) ^ 2) ≤
        D.jW y u v u v) :
    g.inner (q 1) (afs g q J 1 1) (J 1) ≤
      g.inner (q 1) (J 1) (J 1) -
        κ * (C ^ 2 * g.cV (q 1) (J 1) ^ 2 -
          (g.inner (q 1) (J 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) ^ 2) *
          ((1 - (1 - ρ / C) ^ 3) / 3) := by
  have hs : 1 - ρ / C ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hC).mpr hρC), sub_le_self _ (div_nonneg hρ hC.le)⟩
  have h01 : Icc (0 : ℝ) 1 ⊆ I := (Icc_subset_Icc ha.le hb.le).trans hsub
  have hq : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Realization.aVh ow ht).contMDiffWithinAt
  apply sEm D ha hb hs hI ow hsub
    hJ hjac hJ0 hC oM hmin hsec
  intro t ht u v hu hv huv
  have hdist := g.toReal_edist_endpoint_le_of_speed_le hI hq h01 hC hρC
    (fun s hs => (oM s hs).le) ht
  have h := hball (q t) hdist u v
  simpa [aO.oH, hu, hv, huv] using h
end PoincareMT.Conjugate
end
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qc S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {F : Qg (Qa ℝ (Fin 2)) S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
def cyU (p : Fin B.interface.count × Bool) (k : Fin 3) :
    Fin (B.interface.count + 1) × Bool :=
  if k = 0 then (p.1.castSucc, false)
  else if k = 1 then
    if p.2 then (p.1.castSucc, true) else (p.1.succ, false)
  else (p.1.succ, true)
private theorem teD (p : Fin B.interface.count × Bool)
    (z : Qa ℝ (Fin 2)) :
    B.adI p z = B.coordinates (m8.symm
      (a5k (fun _ => 0) (B.aur p.1) (m8 z))) := rfl
theorem b9s (p : Fin B.interface.count × Bool) (k : Fin 3) :
    B.adI p (B.aa5 p k) = B.vertex (B.cyU p k) := by
  rcases p with ⟨i, s⟩
  rw [B.teD]
  cases s <;> fin_cases k
  all_goals
    simp [cyU, aa5, bCf.aa5,
      vertex, a5k, m8,
      (B.a1s i).1, (B.a1s i).2]
private theorem n6w (p : Fin (B.interface.count + 1) × Bool) :
    m8.symm (B.cut p.1, if p.2 then B.interface.height p.1 else 0) ∈
      B.coordinates.source := by
  obtain ⟨i, hi⟩ : ∃ i : Fin B.interface.count, p.1 = i.castSucc ∨ p.1 = i.succ := by
    by_cases h : (p.1 : ℕ) < B.interface.count
    · exact ⟨⟨p.1, h⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨B.agp, Or.inr (Fin.ext ?_)⟩
      have hn := B.interface.count_pos
      have hp := p.1.isLt
      simp only [agp, Fin.val_succ]
      omega
  have ht : B.cut p.1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) := by
    rcases hi with hi | hi
    · rw [hi]
      exact left_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
    · rw [hi]
      exact right_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
  have hh : B.aur i (B.cut p.1) = B.interface.height p.1 := by
    rcases hi with hi | hi
    · rw [hi]
      exact (B.a1s i).1
    · rw [hi]
      exact (B.a1s i).2
  apply (B.pair i).a2C
  change (m8 (m8.symm
      (B.cut p.1, if p.2 then B.interface.height p.1 else 0))).1 ∈
      Icc (B.cut i.castSucc) (B.cut i.succ) ∧ _
  rw [m8.apply_symm_apply]
  refine ⟨ht, ?_⟩
  have hpos := (B.interface.cGQ p.1).1
  change 0 ≤ (if p.2 then B.interface.height p.1 else 0) ∧
    (if p.2 then B.interface.height p.1 else 0) ≤ B.aur i (B.cut p.1)
  rw [hh]
  cases p.2 <;> simp [hpos.le]
theorem vertex_injective : Function.Injective B.vertex := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hp := m8.symm.injective
    (B.coordinates.injOn (B.n6w (i, s))
      (B.n6w (j, t)) h)
  have hij : i = j := B.aof.injective (congrArg Prod.fst hp)
  subst j
  have hs := congrArg Prod.snd hp
  have hpos := (B.interface.cGQ i).1
  cases s <;> cases t <;> simp_all
theorem jmh (p : Fin B.interface.count × Bool) (k : Fin 3)
    (v : Fin (B.interface.count + 1) × Bool) :
    B.adI p (B.aa5 p k) = B.vertex v ↔ B.cyU p k = v := by
  rw [B.b9s, B.vertex_injective.eq_iff]
theorem teE
    (w : (Fin B.interface.count × Bool) → Fin 3 → ℝ)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (i.succ, false)
      then w p k else 0) = w (i, false) 1 + w (j, false) 0 + w (j, true) 0 := by
  classical
  have hstart (m : Fin B.interface.count) : m.castSucc = i.succ ↔ m = j := by
    rw [hij]
    exact Fin.castSucc_inj
  simp_rw [B.jmh]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    cyU]
  simp only [Fin.reduceEq, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq,
    and_true, and_false, Bool.true_eq_false, hstart, Fin.succ_inj, add_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem teF (g : RiemannianMetric 2 S)
    (hF : Qi (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qi (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (i.succ, false)
      then au8 g (B.adI p) (B.aa5 p) k else 0) =
      Real.pi := by
  rw [B.teE
    (fun p k => au8 g (B.adI p) (B.aa5 p) k) i j hij]
  exact B.teG hF hFi g i j hij
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
def afF (g : RiemannianMetric 2 S)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (M : vE) (x : S) : ℝ :=
  ∑ t : M.Triangle, ∑ k : Fin 3, if F (acE M t k) = x then
    au8 g F (acE M t) k else 0
section Reindex
variable (M : vE) {V : Type} [Fintype V] [DecidableEq V]
  (p : V → Qa ℝ (Fin 2)) (hp : Function.Injective p)
  (e : M.Vertex ↪ V) (he : ∀ v, p (e v) = M.position v)
def n6a : M.Triangle ≃ (M.reindex p hp e he).Triangle :=
  Equiv.ofBijective (fun t => ⟨t.1.map e, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩) (by
    constructor
    · intro t u h
      apply Subtype.ext
      exact Finset.map_injective e (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨⟨t, ht⟩, rfl⟩)
theorem tdG (t : M.Triangle) :
    range (acE (M.reindex p hp e he) (n6a M p hp e he t)) =
      range (acE M t) := by
  rw [aJD, aJD]
  change p '' (↑(t.1.map e) : Set V) = M.position '' (t.1 : Set M.Vertex)
  ext x
  simp only [mem_image, Finset.mem_coe, Finset.mem_map]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (he u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, he u⟩
theorem kRG (g : RiemannianMetric 2 S)
    (F : Qg (Qa ℝ (Fin 2)) S) (x : S) :
    afF g F (M.reindex p hp e he) x =
      afF g F M x := by
  unfold afF
  rw [← (n6a M p hp e he).sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  exact d4v g F _ _
    (tdG M p hp e he t) x
end Reindex
theorem n5Q (g : RiemannianMetric 2 S)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (p : Fin 3 → Qa ℝ (Fin 2)) (hp : AffineIndependent ℝ p) (x : S) :
    afF g F (vE.single p hp) x =
      ∑ k : Fin 3, if F (p k) = x then
        au8 g F (a9Z p hp) k else 0 := by
  let t : (vE.single p hp).Triangle := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  let : Unique (vE.single p hp).Triangle := {
    default := t
    uniq := fun s => Subtype.ext (Finset.mem_singleton.mp s.2) }
  unfold afF
  rw [Fintype.sum_unique]
  apply d4v g F
    (acE (vE.single p hp) default) (a9Z p hp) _ x
  rw [aJD]
  change p '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) = range p
  simp
theorem tdt (g : RiemannianMetric 2 S)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (M : vE) (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (v : Fin 3 → M.Vertex) (hv : AffineIndependent ℝ (M.position ∘ v)) (x : S) :
    afF g F (M.c8w f v hv) x =
      ∑ k : Fin 3, if F (M.position (v k)) = x then
        au8 g F (a9Z (M.position ∘ v) hv) k else 0 := by
  rw [vE.c8w, kRG]
  exact n5Q g F _ hv x
theorem tds (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (M : vE) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (v : Fin 3 → M.Vertex) (hv : AffineIndependent ℝ (M.position ∘ v))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range (M.position ∘ v)) ⊆ F.source)
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) (x : S) :
    let b := a9Z (M.position ∘ v) hv
    afF g F (M.dk1 f v hv h0 h1) x =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        if F (auZ f (M.position (v 0)) (M.position (v 1))) = x then Real.pi else 0 := by
  dsimp only
  rw [vE.dk1, kRG]
  simpa only [afF, auZ.neg] using
    n56 g F M (-f) v hv hF hFi hb (by simpa) (by simpa) x
theorem tdr (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (M : vE) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (v : Fin 3 → M.Vertex) (hv : AffineIndependent ℝ (M.position ∘ v))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range (M.position ∘ v)) ⊆ F.source)
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) (x : S) :
    let b := a9Z (M.position ∘ v) hv
    afF g F (M.dk0 f v hv h0 h1 h2) x =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        (if F (auZ f (M.position (v 0)) (M.position (v 1))) = x then Real.pi else 0) +
        (if F (auZ f (M.position (v 0)) (M.position (v 2))) = x then Real.pi else 0) := by
  dsimp only
  rw [vE.dk0, kRG]
  simpa only [afF, auZ.neg] using
    n55 g F M (-f) v hv hF hFi hb
      (by simpa) (by simpa) (by simpa) x
end PoincareMT.Topology.Surface
end
end
section
open Set Filter VectorField MeasureTheory
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
noncomputable def a31
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (Q : RiemannianMetric.a5j g (awf F b)) (i j : Fin 3) : ℝ :=
  ∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second
    (bCd g F b i j) (bsG F b i j)
    (F (AffineMap.lineMap (b i) (b j) t))
theorem n2F
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : Qi (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qi (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r)))
    {i j : Fin 3} (hij : i ≠ j) :
    a31 D F (b.reindex r) R i j =
      c8j r * a31 D F b Q
        (r.symm i) (r.symm j) :=
  s7i D F b r hF hFi hb Q R hij
theorem kQp
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qi (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qi (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    {i j : Fin 3} (hij : i ≠ j) :
    a31 D F b Q j i =
      -a31 D F b Q i j :=
  s7j D F b hF hFi hb Q.first Q.second hij
theorem s7k
    {g : RiemannianMetric 2 S}
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (Q : RiemannianMetric.a5j g (awf F b))
    {x : S} (hx : x ∈ F.target) : bCd g F b 0 1 x = Q.first x := by
  have hx' : x ∈ (awf F b).source := by
    rwa [c8k]
  have hv : aAu 1 - aAu 0 = ((1, 0) : ℝ × ℝ) := by
    simp [aAu]
  simpa only [bCd, bsG, hv] using
    (Q.aligned x hx').symm
theorem s7l
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qi (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qi (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b)) :
    a31 D F b Q 0 1 =
      ∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second Q.first
        (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (fun _ => (1, 0)))
        ((awf F b).symm (t, 0)) := by
  let γ := fun t : ℝ => F (AffineMap.lineMap (b 0) (b 1) t)
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ F.target :=
    F.map_source (hb ((convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self 0)) (subset_convexHull ℝ _ (mem_range_self 1)) ht))
  have hQ : Qi (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Q.first) F.target := by
    simpa only [c8k] using Q.fbk
  have hv : aAu 1 - aAu 0 = ((1, 0) : ℝ × ℝ) := by
    simp [aAu]
  unfold a31
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only
  rw [fbl]
  have aak := dkR F b hF hFi hb 0 1 (Ioo_subset_Icc_self ht)
  have hlocal : ∀ᶠ s in 𝓝 t, bCd g F b 0 1 (γ s) = Q.first (γ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact s7k F b Q (htarget s (Ioo_subset_Icc_self hs))
  have h := D.jk1
    (aak.1.mdifferentiableAt (by simp)) Q.first Q.second
    (((fFM g F b hF hFi (i := 0) (j := 1)
      (by decide)).contMDiffAt (F.open_target.mem_nhds
        (htarget t (Ioo_subset_Icc_self ht)))).mdifferentiableAt (by simp))
    ((hQ.contMDiffAt (F.open_target.mem_nhds
      (htarget t (Ioo_subset_Icc_self ht)))).mdifferentiableAt (by simp))
    hlocal aak.2.symm aak.2.symm
  have hX : bsG F b 0 1 =
      mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (fun _ => (1, 0)) := by
    funext x
    simp only [bsG, hv]
  rw [← hX]
  exact h
variable [Qr S] [BorelSpace S] [T3Space S]
theorem n2G
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qg (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qi (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qi (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b)) :
    (∫ x in F '' convexHull ℝ (range b), D.aF x ∂g.e6) +
      2 * (∑ i : Fin 3, a31 D F b Q i (i + 1)) +
      2 * (∑ i : Fin 3, (Real.pi - au8 g F b i)) = 4 * Real.pi := by
  have h := D.s7m F b hF hFi hb Q
  have hs := kQp D F b hF hFi hb Q
    (i := 0) (j := 2) (by decide)
  rw [Fin.sum_univ_three]
  change (∫ x in F '' convexHull ℝ (range b), D.aF x ∂g.e6) +
    2 * (a31 D F b Q 0 1 +
      a31 D F b Q 1 2 +
      a31 D F b Q 2 0) + _ = _
  rw [hs, s7l D F b hF hFi hb Q]
  have s7n : aAu 2 - aAu 1 = ((-1, 1) : ℝ × ℝ) := by
    simp [aAu]
  have s7o : aAu 2 - aAu 0 = ((0, 1) : ℝ × ℝ) := by
    simp [aAu]
  let e := awf F b
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
  let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
  let W := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
  have hY : bsG F b 0 2 = Y := by
    funext x
    simp only [bsG, s7o, Y, e]
  have hV : bsG F b 1 2 = V := by
    funext x
    simp only [bsG, s7n, V, e]
  have hT : bCd g F b 0 2 = T := by
    funext x
    simp only [bCd, hY, T]
  have hW : bCd g F b 1 2 = W := by
    funext x
    simp only [bCd, hV, W]
  unfold a31
  rw [hY, hV, hT, hW]
  simp only [hn9, kQq] at h
  simpa only [sub_eq_add_neg] using h
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Pointwise
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem zSi
    {v : E3} (hv : ‖v‖ = 1) (c : Real) {r b s : Real}
    (hr : 0 < r) (hb : c + 2 * r ^ 2 < b) (hs : 0 < s)
    (B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = sphere (0 : Hemisphere.Plane v) r) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = bYn v c r ∪
        (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
          (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∪
        agE hv b s hs.ne' B '' ah3 v := by
  obtain ⟨A, hA, F, hF⟩ := zJE hv c hr hb hs
  have f3H : A '' sphere (0 : Hemisphere.Plane v) 1 = sphere (0 : Hemisphere.Plane v) r := by
    have he : (A : Hemisphere.Plane v → Hemisphere.Plane v) = fun x => r • x := funext hA
    rw [he]
    change r • sphere (0 : Hemisphere.Plane v) 1 = _
    rw [smul_sphere' hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  obtain ⟨γ, hγ, hAγ⟩ := qyA hv A
  have cUp : range γ = sphere (0 : Hemisphere.Plane v) r := hAγ.symm.trans f3H
  have hBγ : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ := hB.trans cUp.symm
  have hab : c + (7 * r / 8) ^ 2 < b := by nlinarith [sq_nonneg r]
  obtain ⟨D, iJn, mv9, fjV⟩ := mvg
    hv γ hγ A B hAγ hBγ hab hs
  let Q := bYn v c r
  let C := (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
    (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r)
  let U := agE hv b s hs.ne' B '' ah3 v
  have hDQ : D '' Q = Q := by
    suffices he : EqOn D id Q by simpa only [image_id] using image_congr he
    intro y hy
    exact iJn y (qyT hv c hr hy)
  have hDC : D '' C = C := by
    suffices he : EqOn D id C by simpa only [image_id] using image_congr he
    rintro y ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
    have hqγ : q ∈ range γ := by rw [cUp]; exact hq
    obtain ⟨p, rfl⟩ := hqγ
    exact mv9 t p
  refine ⟨F.trans D.symm, ?_⟩
  apply D.injective.image_injective
  change D '' ((D.symm ∘ F) '' sphere (0 : E3) 1) = D '' (Q ∪ C ∪ U)
  rw [image_comp, image_image]
  simp only [D.apply_symm_apply, image_id']
  rw [image_union, image_union, hDQ, hDC, fjV]
  exact hF
end Poincare.Manifold.kG
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem eAr {v : E3}
    (Q : Set (Hemisphere.Plane v)) (a b : Real) :
    aYk Q a b =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) '' (Icc a b ×ˢ Q) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
theorem zNP {v : E3}
    (Q : Set (Hemisphere.Plane v)) (a b : Real) :
    aYk (bVH v '' Q) (-b) (-a) = aYk Q a b := by
  ext y
  constructor
  · rintro ⟨⟨_, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
    refine ⟨(x, -t), ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
    simp only [jfv, neg_smul, smul_neg]
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    refine ⟨(bVH v x, -t),
      ⟨mem_image_of_mem _ hx, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
    simp only [jfv, neg_smul, smul_neg, neg_neg]
theorem zNQ {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (Q : Set (Hemisphere.Plane v)) (a b s : Real) (hs : s ≠ 0) :
    (agE (by simpa using hv : ‖-v‖ = 1)
      (-b) (-s) (neg_ne_zero.mpr hs) (eHz v A) ''
        ah3 (-v)) ∪
      aYk (bVH v '' Q) (-b) (-a) =
    (agE hv b s hs A '' ah3 v) ∪
      aYk Q a b := by
  rw [zNR, zNP]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private theorem muc {x y z : Real} (h : x^2+y^2+z^2=1) :
    vector x y z ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hn := EuclideanSpace.norm_sq_eq (vector x y z)
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, c3L, drX, cKR] at hn
  nlinarith [norm_nonneg (vector x y z)]
theorem qqE : eYT.Nonempty := by
  refine ⟨⟨vector 0 0 (-1), muc (by norm_num)⟩, ?_⟩
  change height _ < 1 ∧ (-1 : Real) < dsn
  rw [bga]
  simp only [c3L, drX, cKR]
  constructor
  · norm_num
  · linarith [gOH.1]
theorem qqG : eYU.Nonempty := by
  refine ⟨⟨vector (-3/5) 0 (4/5), muc (by norm_num)⟩, ?_⟩
  change height _ < 1 ∧ dsn < (4/5 : Real)
  rw [bga]
  simp only [c3L, drX, cKR]
  constructor
  · norm_num
  · have hu : bt6 < (7/10 : Real) := by
      dsimp [bt6]
      linarith [j7o.2]
    linarith [gOH.2]
theorem qqI : bYk.Nonempty := by
  refine ⟨⟨vector (4/5) 0 (3/5), muc (by norm_num)⟩, ?_⟩
  change 13/10 < height _
  rw [bga]
  norm_num
end Poincare.Manifold.kG.Saddle.Nested
end
end
