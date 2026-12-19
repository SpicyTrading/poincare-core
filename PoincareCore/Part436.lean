/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part433
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
def e5b (u v a b alpha beta : ℝ) : Set X0 :=
  (Q0) ⁻¹' ((AddCircle.nV p u v ×ˢ AddCircle.nV p a b) ×ˢ
    AddCircle.nV p alpha beta)
private theorem gYo {l r : ℝ} (hlr : l ≤ r) (oT : r < l + p) :
    frontier (AddCircle.nV p l r) = {(l : C0), (r : C0)} :=
  AddCircle.d0i p (c := (l + r - p) / 2)
    (by linarith) hlr (by linarith)
theorem naZ (u v a b alpha beta : ℝ) :
    e5b u v a b alpha beta =
      (fun z : E3 => (Q0).symm (((z.1.1 : C0), (z.1.2 : C0)), (z.2 : C0))) ''
        ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, ht, c8h⟩, ⟨s, hs, heqs⟩⟩, ⟨r, hr, i1b⟩⟩
    refine ⟨((t, s), r), ⟨⟨ht, hs⟩, hr⟩, ?_⟩
    apply (Q0).injective
    rw [(Q0).apply_symm_apply]
    exact Prod.ext (Prod.ext c8h heqs) i1b
  · rintro ⟨z, hz, rfl⟩
    change (Q0) ((Q0).symm _) ∈
      ((AddCircle.nV p u v ×ˢ AddCircle.nV p a b) ×ˢ
        AddCircle.nV p alpha beta)
    rw [(Q0).apply_symm_apply]
    exact ⟨⟨⟨z.1.1, hz.1.1, rfl⟩, ⟨z.1.2, hz.1.2, rfl⟩⟩, ⟨z.2, hz.2, rfl⟩⟩
theorem na0
    {u v a b alpha beta : ℝ} (huv : u ≤ v) (hab : a ≤ b) (aal : alpha ≤ beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (x : X0) :
    x ∈ frontier (e5b u v a b alpha beta) ↔
      x ∈ e5b u v a b alpha beta ∧
        ((Q0 x).1.1 ∈ ({(u : C0), (v : C0)} : Set C0) ∨
         (Q0 x).1.2 ∈ ({(a : C0), (b : C0)} : Set C0) ∨
         (Q0 x).2 ∈ ({(alpha : C0), (beta : C0)} : Set C0)) := by
  have htu := (AddCircle.br5 p u v).isClosed
  have hsa := (AddCircle.br5 p a b).isClosed
  have hna := (AddCircle.br5 p alpha beta).isClosed
  have htf : {(u : C0), (v : C0)} ⊆ AddCircle.nV p u v := by
    rw [← gYo huv apq]
    exact htu.frontier_subset
  have hsf : {(a : C0), (b : C0)} ⊆ AddCircle.nV p a b := by
    rw [← gYo hab kJ]
    exact hsa.frontier_subset
  have hnf : {(alpha : C0), (beta : C0)} ⊆ AddCircle.nV p alpha beta := by
    rw [← gYo aal fO]
    exact hna.frontier_subset
  rw [e5b, ← (Q0).preimage_frontier]
  simp only [frontier_prod_eq, closure_prod_eq, htu.closure_eq, hsa.closure_eq,
    hna.closure_eq, gYo huv apq, gYo hab kJ,
    gYo aal fO, mem_preimage, mem_union, mem_prod]
  aesop
theorem ab54
    {u v a b alpha beta : ℝ} (huv : u ≤ v) (hab : a ≤ b) (aal : alpha ≤ beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p) :
    (fun z : E3 => (Q0).symm (((z.1.1 : C0), (z.1.2 : C0)), (z.2 : C0))) ''
        frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) =
      frontier (e5b u v a b alpha beta) := by
  let proj : E3 → X0 := fun z => (Q0).symm (((z.1.1 : C0), (z.1.2 : C0)), (z.2 : C0))
  have hreal (z : E3) : z ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ↔
      z ∈ ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ∧
        (z.1.1 ∈ ({u, v} : Set ℝ) ∨ z.1.2 ∈ ({a, b} : Set ℝ) ∨ z.2 ∈ ({alpha, beta} : Set ℝ)) := by
    simp only [frontier_prod_eq, closure_prod_eq, closure_Icc, frontier_Icc huv,
      frontier_Icc hab, frontier_Icc aal, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_Icc]
    aesop
  have hcoe {l r z : ℝ} (hw : r < l + p) (hlr : l ≤ r) (hz : z ∈ Icc l r) :
      (z : C0) ∈ ({(l : C0), (r : C0)} : Set C0) ↔ z ∈ ({l, r} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show z ∈ Ico l (l + p) from ⟨hz.1, hz.2.trans_lt hw⟩)
      (show l ∈ Ico l (l + p) from ⟨le_rfl, by norm_num⟩),
      AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show z ∈ Ico l (l + p) from ⟨hz.1, hz.2.trans_lt hw⟩)
      (show r ∈ Ico l (l + p) from ⟨hlr, hw⟩)]
  have hmark (z : E3) (hz : z ∈ ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) :
      proj z ∈ frontier (e5b u v a b alpha beta) ↔
        z ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
    rw [na0 huv hab aal apq kJ fO,
      hreal]
    have hm : proj z ∈ e5b u v a b alpha beta := by
      rw [naZ]
      exact ⟨z, hz, rfl⟩
    simp only [hm, hz, true_and, proj, (Q0).apply_symm_apply]
    rw [hcoe apq huv hz.1.1, hcoe kJ hab hz.1.2, hcoe fO aal hz.2]
  apply Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact (hmark z (((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).frontier_subset hz)).mpr hz
  · intro x hx
    have hm := (na0
      huv hab aal apq kJ fO x).mp hx |>.1
    rw [naZ] at hm
    obtain ⟨z, hz, rfl⟩ := hm
    exact ⟨z, (hmark z hz).mp hx, rfl⟩
private theorem rsB {a b : ℝ} (hab : a < b) (hw : b < a + p) :
    AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : C0), (b : C0)} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    by_cases htop : t = a + p
    · exact Or.inl (htx.symm.trans (htop ▸ AddCircle.coe_add_period p a))
    · have htI : t ∈ Ico a (a + p) := ⟨hab.le.trans ht.1, lt_of_le_of_ne ht.2 htop⟩
      have hsI : s ∈ Ico a (a + p) := ⟨hs.1, hs.2.trans_lt hw⟩
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI htI).mp (hsx.trans htx.symm)
      have hsb : s = b := le_antisymm hs.2 (heq ▸ ht.1)
      exact Or.inr (hsx.symm.trans (congrArg (fun r : ℝ => (r : C0)) hsb))
  · rintro (rfl | rfl)
    · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
        ⟨a + p, ⟨hw.le, le_rfl⟩, AddCircle.coe_add_period p a⟩⟩
    · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hw.le⟩, rfl⟩⟩
def kqe (alpha beta a b : ℝ) (u v : Bool → ℝ)
    (label : Bool × Bool) : Set X0 :=
  e5b
    (if label.2 then v label.1 else u label.1)
    (if label.2 then u label.1 + p else v label.1)
    (if label.1 then b else a) (if label.1 then a + p else b) alpha beta
theorem ab55
    {alpha beta a b : ℝ} {u v : Bool → ℝ}
    (aal : alpha < beta) (fO : beta < alpha + p)
    (hab : a < b) (kJ : b < a + p)
    (huv : ∀ s, u s < v s) (apq : ∀ s, v s < u s + p)
    (i j : Bool × Bool) (hij : i ≠ j) :
    kqe alpha beta a b u v i ∩
        kqe alpha beta a b u v j ⊆
      frontier (kqe alpha beta a b u v i) := by
  intro x hx
  have aq1 {l r : ℝ} (hlr : l < r) (hw : r < l + p) (s : Bool) :
      (if s then l + p else r) < (if s then r else l) + p ∧
      (if s then r else l) ≤ (if s then l + p else r) := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  apply (na0
    (aq1 (huv i.1) (apq i.1) i.2).2 (aq1 hab kJ i.1).2 aal.le
    (aq1 (huv i.1) (apq i.1) i.2).1 (aq1 hab kJ i.1).1 fO x).mpr
  refine ⟨hx.1, ?_⟩
  by_cases hs : i.1 = j.1
  · have ht : i.2 ≠ j.2 := fun h => hij (Prod.ext hs h)
    have hm : (Q0 x).1.1 ∈ ({(u i.1 : C0), (v i.1 : C0)} : Set C0) := by
      rw [← rsB (huv i.1) (apq i.1)]
      have hxi := hx.1.1.1
      have hxj := hx.2.1.1
      change (Q0 x).1.1 ∈ AddCircle.nV p
        (if i.2 then v i.1 else u i.1) (if i.2 then u i.1 + p else v i.1) at hxi
      change (Q0 x).1.1 ∈ AddCircle.nV p
        (if j.2 then v j.1 else u j.1) (if j.2 then u j.1 + p else v j.1) at hxj
      rw [← hs] at hxj
      cases hi : i.2 <;> cases hj : j.2 <;> simp only [hi, hj, ↓reduceIte] at hxi hxj ht
      · exact (ht rfl).elim
      · exact ⟨hxi, hxj⟩
      · exact ⟨hxj, hxi⟩
      · exact (ht rfl).elim
    left
    cases i.2 <;> simpa only [Bool.false_eq_true, ↓reduceIte,
      AddCircle.coe_add_period, Set.pair_comm] using hm
  · have hm : (Q0 x).1.2 ∈ ({(a : C0), (b : C0)} : Set C0) := by
      rw [← rsB hab kJ]
      have hxi := hx.1.1.2
      have hxj := hx.2.1.2
      change (Q0 x).1.2 ∈ AddCircle.nV p
        (if i.1 then b else a) (if i.1 then a + p else b) at hxi
      change (Q0 x).1.2 ∈ AddCircle.nV p
        (if j.1 then b else a) (if j.1 then a + p else b) at hxj
      cases hi : i.1 <;> cases hj : j.1 <;> simp only [hi, hj, ↓reduceIte] at hxi hxj hs
      · exact (hs True.intro).elim
      · exact ⟨hxi, hxj⟩
      · exact ⟨hxj, hxi⟩
      · exact (hs True.intro).elim
    right; left
    cases i.1 <;> simpa only [Bool.false_eq_true, ↓reduceIte,
      AddCircle.coe_add_period, Set.pair_comm] using hm
end PoincareMT.aY
end
