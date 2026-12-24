module

public import DCH.Unified.Bootstrap.PrimaryRBTree
public import DCH.Unified.Bootstrap.PrimaryChunkDLL
public import DCH.Unified.Bootstrap.PrimaryChunkOps
public import DCH.Unified.Bootstrap.PrimaryChunkRB
import Mathlib.Tactic

/-! Part 3a-3b of the polymorphic 12-field primary catalog: complete chunk-tree
window reader (`readWindowSc`), RB window deleter (`deleteWindowRB12`), in-place
DLL window splicer (`spliceWindowSc`), and full local chunk-tree deletion repair
(`repairChunkTree12`) matching `Catalog.update` / `RecordCatalog.eraseRows`
with 100% hardware `.release` reclamation and zero leaked rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryChunkTree
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree Kinetic DCH.Columns.TreeMachine RBTree RBNode
open DCH.Unified.Bootstrap.PrimaryTicket
open DCH.Unified.Bootstrap.PrimaryCallList
open DCH.Unified.Bootstrap.PrimaryRBTree
open DCH.Unified.Bootstrap.PrimaryChunkDLL
open DCH.Unified.Bootstrap.PrimaryChunkOps
open DCH.Unified.Bootstrap.PrimaryChunkRB
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open DCH.Unified.Bootstrap.PolyPage
open FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Structural Helpers (`references_of_toList`, `packList_len_mul_le`, `chunkDLL_split3`) -/

section Helpers

/-- Any RB-tree whose `toList` pointers lie in `ids` satisfies `References ids t`. -/
theorem references_of_toList {ids : Finset ℕ} {t : Tree}
    (h : ∀ w ∈ (contents id t).toList, ∃ a ∈ ids, w = .ptr a) :
    References ids t := by
  induction t with
  | nil => trivial
  | node c l v r il ir =>
    have hmem : ∀ w, w ∈ (contents id (.node c l v r)).toList ↔
        w ∈ (contents id l).toList ∨ w = v.data ∨ w ∈ (contents id r).toList := fun w => by
      simp [contents, RBNode.map, RBNode.toList_node]
    refine ⟨?_, il fun w hw => h w ((hmem w).mpr (.inl hw)),
      ir fun w hw => h w ((hmem w).mpr (.inr (.inr hw)))⟩
    exact h v.data ((hmem _).mpr (.inr (.inl rfl)))

/-- Distinct points in `tickets` have distinct ticket addresses. -/
theorem pointAt12_point_inj {tickets : Rows 12} {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {p q : Point}
    (hp : PointAt12 tickets (tkAddr (tag p)) (Row.ofPoint tag p))
    (hq : PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (heq : tkAddr (tag p) = tkAddr (tag q)) : p = q := by
  obtain ⟨rP, rdP, hP0, hP1, _⟩ := hp
  obtain ⟨rQ, rdQ, hQ0, hQ1, _⟩ := hq
  rw [heq] at rdP
  have hr : rP = rQ := Option.some.inj (rdP.symm.trans rdQ)
  subst hr
  have hx : p.1 = q.1 := Word.scalar.inj (hP0.symm.trans hQ0)
  have hy : p.2 = q.2 := Word.scalar.inj (hP1.symm.trans hQ1)
  exact Prod.ext hx hy

/-- Every well-packed chunk list obeys `cs.length * h ≤ xs.length + h`. -/
theorem packList_len_mul_le {h : ℕ} (hpos : 0 < h) (xs : List Point) :
    (packList h xs).length * h ≤ xs.length + h := by
  obtain ⟨hflat, hwp⟩ := packList_spec h hpos xs
  by_cases hle1 : (packList h xs).length ≤ 1
  · calc (packList h xs).length * h ≤ 1 * h := Nat.mul_le_mul_right h hle1
      _ = h := Nat.one_mul h
      _ ≤ xs.length + h := Nat.le_add_left h xs.length
  · have hge : ∀ c ∈ packList h xs, h ≤ c.length := fun c hc => by
      rcases (hwp c hc).2.2 with hge | hsing
      · exact hge
      · rw [hsing] at hle1; simp at hle1
    have hsum : (packList h xs).length * h ≤ ((packList h xs).map List.length).sum := by
      have := List.sum_le_sum (l := packList h xs) (f := fun _ => h) (g := List.length) hge
      simpa using this
    rw [← List.length_flatten, hflat] at hsum
    omega

/-- Read any chunk's point list directly from `ChunkDLL12`. -/
theorem chunkDLL_mem_ptList {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    (hdis : chRows.Disjoint ptRows) {e : ChunkEntry} (he : e ∈ es) :
    ∃ row ptH, (chRows ∪ ptRows).lookup e.addr = some row ∧ row 1 = ptH ∧
      PointList12 tkAddr tag (chRows ∪ ptRows) ptH e.pts := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => cases he
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at he; subst he
      obtain ⟨_, _, row, rfl, _, ⟨ptH, _, _, r1, hpt⟩, _⟩ := h
      refine ⟨row, ptH, by simp [Finmap.lookup_union_left (rows_singleton_mem.mpr rfl)], r1, ?_⟩
      exact hpt.pointList12_self.mono fun i r rd => by
        have hnC : i ∉ (Finmap.singleton e.addr row : Rows 12) := fun m => hdis i m (Finmap.mem_of_lookup_eq_some rd)
        rw [Finmap.lookup_union_right hnC, rd]
    | cons b bs =>
      obtain ⟨_, _, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt,
        ⟨_, ⟨ptH, _, _, r1, hpt1⟩, _⟩, htail⟩ := h
      rcases List.mem_cons.mp he with rfl | hr
      · refine ⟨row, ptH, by simp [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))], r1, ?_⟩
        exact hpt1.pointList12_self.mono fun i r rd => by
          have hmP : i ∈ pt1 := Finmap.mem_of_lookup_eq_some rd
          have hnC : i ∉ chRest.insert e.addr row := fun m => hdis i m (Finmap.mem_union.mpr (.inl hmP))
          rw [Finmap.lookup_union_right hnC, Finmap.lookup_union_left hmP, rd]
      · have hdisR : chRest.Disjoint ptRest := fun i h1 h2 =>
          hdis i (Finmap.mem_insert.mpr (.inr h1)) (Finmap.mem_union.mpr (.inr h2))
        obtain ⟨rE, ptHE, rdR, r1E, hptE⟩ := ih htail hdisR hr
        have hlift : ∀ i r, (chRest ∪ ptRest).lookup i = some r →
            (chRest.insert a.addr row ∪ (pt1 ∪ ptRest)).lookup i = some r := by
          intro i r rd
          by_cases hmC : i ∈ chRest
          · have hne : i ≠ a.addr := fun eq => haNot (eq ▸ Finmap.mem_keys.mpr hmC)
            rw [Finmap.lookup_union_left hmC] at rd
            rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hmC)), Finmap.lookup_insert_of_ne _ hne, rd]
          · rw [Finmap.lookup_union_right hmC] at rd
            have hmP : i ∈ ptRest := Finmap.mem_of_lookup_eq_some rd
            have hnC : i ∉ chRest.insert a.addr row := fun m => hdis i m (Finmap.mem_union.mpr (.inr hmP))
            have hnP1 : i ∉ pt1 := fun m => hdisPt i m hmP
            rw [Finmap.lookup_union_right hnC, Finmap.lookup_union_right hnP1, rd]
        exact ⟨rE, ptHE, hlift _ _ rdR, r1E, hptE.mono hlift⟩

/-- 3-way split of `es = pre ++ x :: post` into `(leftEs, prev?, x, next?, rightEs)`. -/
theorem list_window_split {α : Type*} (pre post : List α) (x : α) :
    let prev? := pre.getLast?
    let leftEs := pre.dropLast
    let next? := post.head?
    let rightEs := post.tail
    pre ++ x :: post = leftEs ++ (prev?.toList ++ [x] ++ next?.toList) ++ rightEs ∧
    (prev? = none → leftEs = []) ∧
    (next? = none → rightEs = []) ∧
    (prev?.toList ++ [x] ++ next?.toList).length ≤ 3 := by
  dsimp only
  have hpre : pre = pre.dropLast ++ pre.getLast?.toList := by
    cases pre with
    | nil => simp
    | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      rw [List.getLast?_eq_some_getLast hne, Option.toList_some, List.dropLast_append_getLast hne]
  have hpost : post = post.head?.toList ++ post.tail := by
    cases post <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hpre, hpost]
    simp [List.append_assoc]
  · intro h; cases pre with
    | nil => rfl
    | cons a as => simp at h
  · intro h; cases post with
    | nil => rfl
    | cons a as => simp at h
  · cases pre.getLast? <;> cases post.head? <;> simp

theorem chunkEntries_flatMap_last (es : List ChunkEntry) :
    (es.flatMap ChunkEntry.pts).getLast? = es.getLast?.map ChunkEntry.last := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    cases rest with
    | nil => simp [ChunkEntry.last, List.getLast?_eq_some_getLast e.ne]
    | cons e2 rs =>
      have hne : (e2 :: rs).flatMap ChunkEntry.pts ≠ [] := by
        simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro h; exact False.elim (e2.ne h)
      rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne, ih]
      simp

theorem chunkEntries_flatMap_head (es : List ChunkEntry) :
    (es.flatMap ChunkEntry.pts).head? = es.head?.map ChunkEntry.first := by
  cases es with
  | nil => simp
  | cons e rest =>
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ e.ne]
    simp [ChunkEntry.first, List.head?_eq_some_head e.ne]

/-- 3-way split of a `ChunkDLL12` along `es = leftEs ++ retiredEs ++ rightEs`
where `retiredEs = prev?.toList ++ [eC] ++ next?.toList`, together with every
boundary lookup needed by `readWindowSc` and `spliceWindowSc`. -/
theorem chunkDLL_split3 {tkAddr tag chRows ptRows dllH dllT}
    {leftEs rightEs : List ChunkEntry} {prev? next? : Option ChunkEntry} {eC : ChunkEntry}
    (hprevNil : prev? = none → leftEs = [])
    (hnextNil : next? = none → rightEs = [])
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil dllH dllT
      (leftEs ++ (prev?.toList ++ [eC] ++ next?.toList) ++ rightEs)) :
    let retiredEs := prev?.toList ++ [eC] ++ next?.toList
    let leftOut := Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr)
    let rightOut := Option.elim rightEs.head? .nil (fun e => .ptr e.addr)
    let prevW := Option.elim prev? .nil (fun e => .ptr e.addr)
    let nextW := Option.elim next? .nil (fun e => .ptr e.addr)
    ∃ chL chRet chR ptL ptRet ptR headL tailL headRet tailRet headR tailR rC,
      chRows = chL ∪ chRet ∪ chR ∧
      chL.Disjoint chRet ∧ chL.Disjoint chR ∧ chRet.Disjoint chR ∧
      ptRows = ptL ∪ ptRet ∪ ptR ∧
      ptL.Disjoint ptRet ∧ ptL.Disjoint ptR ∧ ptRet.Disjoint ptR ∧
      ChunkDLL12 tkAddr tag chL ptL .nil headRet headL tailL leftEs ∧
      ChunkDLL12 tkAddr tag chRet ptRet leftOut rightOut headRet tailRet retiredEs ∧
      ChunkDLL12 tkAddr tag chR ptR tailRet .nil headR tailR rightEs ∧
      (leftEs ≠ [] → dllH = headL) ∧
      (rightEs ≠ [] → dllT = tailR) ∧
      headRet = (if prev?.isSome then prevW else .ptr eC.addr) ∧
      chRows.lookup eC.addr = some rC ∧ rC 4 = prevW ∧ rC 5 = nextW ∧
      (∀ eP, prev? = some eP → ∃ rP, chRows.lookup eP.addr = some rP ∧ rP 4 = leftOut) ∧
      (∀ eL, leftEs.getLast? = some eL → ∃ rL, chRows.lookup eL.addr = some rL ∧ rL 3 = .ptr (tkAddr (tag eL.last))) ∧
      (∀ eN, next? = some eN → ∃ rN, chRows.lookup eN.addr = some rN ∧ rN 5 = rightOut) ∧
      (∀ eR, rightEs.head? = some eR → ∃ rR, chRows.lookup eR.addr = some rR ∧ rR 2 = .ptr (tkAddr (tag eR.first))) := by
  intro retiredEs leftOut rightOut prevW nextW
  have hretNe : retiredEs ≠ [] := by simp [retiredEs]
  obtain ⟨chLR, chR, ptLR, ptR, headLR, tailLR, headR, tailR,
    hch1, hdisLR_R, hpt1, hdisPtLR_R, hdllLR, hdllR, _, hRnil, hRboth⟩ := hdll.split_append
  obtain ⟨chL, chRet, ptL, ptRet, headL, tailL, headRet, tailRet,
    hch2, hdisL_Ret, hpt2, hdisPtL_Ret, hdllL, hdllRet, _, _, hLboth⟩ := hdllLR.split_append
  have hretHd : Option.elim retiredEs.head? rightOut (fun e => .ptr e.addr) = headRet := by
    rcases hdllRet.ends with ⟨habs, _⟩ | ⟨eH, _, _, _, hhd, _, hH, _⟩
    · exact False.elim (hretNe habs)
    · rw [hhd, Option.elim_some, hH]
  have hretLast : Option.elim (leftEs ++ retiredEs).getLast? .nil (fun e => .ptr e.addr) = tailRet := by
    rcases hdllRet.ends with ⟨habs, _⟩ | ⟨_, _, eT, _, _, hlast, _, hT, _⟩
    · exact False.elim (hretNe habs)
    · rw [List.getLast?_append_of_ne_nil _ hretNe, hlast, Option.elim_some, hT]
  have hheadRetEq : headRet = (if prev?.isSome then prevW else .ptr eC.addr) := by
    rcases hdllRet.ends with ⟨habs, _⟩ | ⟨eH, _, _, _, hhd, _, hH, _⟩
    · exact False.elim (hretNe habs)
    · cases prev? with
      | none =>
        simp only [Option.toList_none, List.nil_append, List.cons_append, List.head?_cons] at hhd
        obtain rfl := Option.some.inj hhd; simpa using hH
      | some eP =>
        simp only [Option.toList_some, List.cons_append, List.head?_cons] at hhd
        obtain rfl := Option.some.inj hhd; simpa [prevW] using hH
  have hdisL_R : chL.Disjoint chR := fun i h1 h2 => hdisLR_R i (hch2 ▸ Finmap.mem_union.mpr (.inl h1)) h2
  have hdisRet_R : chRet.Disjoint chR := fun i h1 h2 => hdisLR_R i (hch2 ▸ Finmap.mem_union.mpr (.inr h1)) h2
  have hdisPtL_R : ptL.Disjoint ptR := fun i h1 h2 => hdisPtLR_R i (hpt2 ▸ Finmap.mem_union.mpr (.inl h1)) h2
  have hdisPtRet_R : ptRet.Disjoint ptR := fun i h1 h2 => hdisPtLR_R i (hpt2 ▸ Finmap.mem_union.mpr (.inr h1)) h2
  have hchAll : chRows = chL ∪ chRet ∪ chR := by rw [hch1, hch2]
  have hptAll : ptRows = ptL ∪ ptRet ∪ ptR := by rw [hpt1, hpt2]
  have liftL : ∀ i r, chL.lookup i = some r → chRows.lookup i = some r := fun i r rd => by
    rw [hchAll, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have liftRet : ∀ i r, chRet.lookup i = some r → chRows.lookup i = some r := fun i r rd => by
    have hm := Finmap.mem_of_lookup_eq_some rd
    have hnL : i ∉ chL := fun m => hdisL_Ret i m hm
    rw [hchAll, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hm)),
      Finmap.lookup_union_right hnL, rd]
  have liftR : ∀ i r, chR.lookup i = some r → chRows.lookup i = some r := fun i r rd => by
    have hm := Finmap.mem_of_lookup_eq_some rd
    have hnLR : i ∉ chL ∪ chRet := fun m => (Finmap.mem_union.mp m).elim (fun h1 => hdisL_R i h1 hm) (fun h2 => hdisRet_R i h2 hm)
    rw [hchAll, Finmap.lookup_union_right hnLR, rd]
  have hdllRet' := hdllRet
  rw [List.append_assoc prev?.toList [eC]] at hdllRet'
  obtain ⟨chP, chCN, _, _, _, _, _, _, hchRet1, hdisP_CN, _, _, hdllP, hdllCN, _, _, _⟩ :=
    hdllRet'.split_append
  obtain ⟨chC, chN, _, _, _, _, _, _, hchCN1, hdisC_N, _, _, hdllC, hdllN, _, _, _⟩ :=
    hdllCN.split_append
  rcases hdllC.ends with ⟨habs, _⟩ | ⟨e1, rC, eT, rT, hhdC, hlastC, _, _, rdC, _, rC4, rdT, _, rC5, _⟩
  · simp at habs
  have he1Eq : e1 = eC := Option.some.inj hhdC.symm
  subst e1
  have heT : eT = eC := Option.some.inj hlastC.symm
  subst eT
  have heR := Option.some.inj (rdT.symm.trans rdC)
  subst rT
  have hrdCRet : chRet.lookup eC.addr = some rC := by
    have hmC : eC.addr ∈ chC := Finmap.mem_of_lookup_eq_some rdC
    have hmCN : eC.addr ∈ chC ∪ chN := Finmap.mem_union.mpr (.inl hmC)
    have hnP : eC.addr ∉ chP := fun m => hdisP_CN eC.addr m (hchCN1 ▸ hmCN)
    rw [hchRet1, Finmap.lookup_union_right hnP, hchCN1, Finmap.lookup_union_left hmC, rdC]
  have hrC4 : rC 4 = prevW := by
    rw [rC4]; cases prev? with
    | none => simp [prevW, hprevNil rfl]
    | some eP => simp [prevW]
  have hrC5 : rC 5 = nextW := by
    rw [rC5]; cases next? with
    | none => simp [nextW, hnextNil rfl]
    | some eN => simp [nextW]
  have hdllH_eq : leftEs ≠ [] → dllH = headL := fun hneL => by
    have h1 : headLR = headL := (hLboth hneL hretNe).1
    cases rightEs with
    | nil => exact (hRnil rfl).1.trans h1
    | cons _ _ => exact (hRboth (by simp [hneL]) (List.cons_ne_nil _ _)).1.trans h1
  have hdllT_eq : rightEs ≠ [] → dllT = tailR := fun hneR =>
    (hRboth (by simp) hneR).2
  refine ⟨chL, chRet, chR, ptL, ptRet, ptR, headL, tailL, headRet, tailRet, headR, tailR, rC,
    hchAll, hdisL_Ret, hdisL_R, hdisRet_R, hptAll, hdisPtL_Ret, hdisPtL_R, hdisPtRet_R,
    hretHd ▸ hdllL, hdllRet, hretLast ▸ hdllR, hdllH_eq, hdllT_eq, hheadRetEq,
    liftRet _ _ hrdCRet, hrC4, hrC5, ?_, ?_, ?_, ?_⟩
  · intro eP hP
    rw [hP] at hdllP
    rcases hdllP.ends with ⟨habs, _⟩ | ⟨e1, rP, _, _, hhdP, _, _, _, rdP, _, rP4, _, _, _, _⟩
    · simp at habs
    have h1 : e1 = eP := Option.some.inj hhdP.symm
    subst e1
    refine ⟨rP, liftRet _ _ ?_, rP4⟩
    rw [hchRet1, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rdP), rdP]
  · intro eL hL
    rcases hdllL.ends with ⟨rfl, _⟩ | ⟨_, _, eT, rL, _, hlastL, _, _, _, _, _, rdL, rL3, _, _⟩
    · simp at hL
    have h1 : eT = eL := Option.some.inj (hlastL.symm.trans hL)
    subst eT
    exact ⟨rL, liftL _ _ rdL, rL3⟩
  · intro eN hN
    rw [hN] at hdllN
    rcases hdllN.ends with ⟨habs, _⟩ | ⟨_, _, eT, rN, _, hlastN, _, _, _, _, _, rdN, _, rN5, _⟩
    · simp at habs
    have h1 : eT = eN := Option.some.inj hlastN.symm
    subst eT
    refine ⟨rN, liftRet _ _ ?_, rN5⟩
    have hmN : eN.addr ∈ chN := Finmap.mem_of_lookup_eq_some rdN
    have hnC : eN.addr ∉ chC := fun m => hdisC_N eN.addr m hmN
    have hnP : eN.addr ∉ chP := fun m => hdisP_CN eN.addr m (hchCN1 ▸ Finmap.mem_union.mpr (.inr hmN))
    rw [hchRet1, Finmap.lookup_union_right hnP, hchCN1, Finmap.lookup_union_right hnC, rdN]
  · intro eR hR
    rcases hdllR.ends with ⟨rfl, _⟩ | ⟨eH, rR, _, _, hhdR, _, _, _, rdR, rR2, _, _, _, _, _⟩
    · simp at hR
    have h1 : eH = eR := Option.some.inj (hhdR.symm.trans hR)
    subst eH
    exact ⟨rR, liftR _ _ rdR, rR2⟩

end Helpers

/-! ### 2. Part A: Window Lookup (`readWindowSc`), RB Deletion (`deleteWindowRB12`), & `locateAndDeleteWindow12` -/

section PartA

/-- Read `prev, next, leftOut, rightOut, leftTk, rightTk` around `g.rCenterCh`
without modifying the heap. -/
def readWindowSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .seq (ops [.read g.rCenterCh 4 g.rPrevCh, .read g.rCenterCh 5 g.rNextCh])
    (.seq
      (.branch (.equal g.rPrevCh g.rNil)
        (ops [.assignment (.clear g.rLeftOut), .assignment (.clear g.rLeftTk)])
        (.seq (ops [.read g.rPrevCh 4 g.rLeftOut])
          (.branch (.equal g.rLeftOut g.rNil)
            (ops [.assignment (.clear g.rLeftTk)])
            (ops [.read g.rLeftOut 3 g.rLeftTk]))))
      (.branch (.equal g.rNextCh g.rNil)
        (ops [.assignment (.clear g.rRightOut), .assignment (.clear g.rRightTk)])
        (.seq (ops [.read g.rNextCh 5 g.rRightOut])
          (.branch (.equal g.rRightOut g.rNil)
            (ops [.assignment (.clear g.rRightTk)])
            (ops [.read g.rRightOut 2 g.rRightTk])))))

theorem readWindowSc_cost {R : ℕ} (g : ChunkRegs R) : (readWindowSc g).cost ≤ 24 := by
  simp [readWindowSc, ops, Script.cost]

theorem readWindowSc_exec {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {leftEs rightEs : List ChunkEntry} {prev? next? : Option ChunkEntry} {eC : ChunkEntry}
    {rC : Fin 12 → Word}
    (hprevNil : prev? = none → leftEs = [])
    (hnextNil : next? = none → rightEs = [])
    (hcur : s.reg g.rCenterCh = .ptr eC.addr) (hnil : s.reg g.rNil = .nil)
    (hrdC : s.heap.lookup eC.addr = some rC)
    (hrC4 : rC 4 = Option.elim prev? .nil (fun e => .ptr e.addr))
    (hrC5 : rC 5 = Option.elim next? .nil (fun e => .ptr e.addr))
    (hrdP : ∀ eP, prev? = some eP → ∃ rP, s.heap.lookup eP.addr = some rP ∧
      rP 4 = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr))
    (hrdL : ∀ eL, leftEs.getLast? = some eL → ∃ rL, s.heap.lookup eL.addr = some rL ∧
      rL 3 = .ptr (tkAddr (tag eL.last)))
    (hrdN : ∀ eN, next? = some eN → ∃ rN, s.heap.lookup eN.addr = some rN ∧
      rN 5 = Option.elim rightEs.head? .nil (fun e => .ptr e.addr))
    (hrdR : ∀ eR, rightEs.head? = some eR → ∃ rR, s.heap.lookup eR.addr = some rR ∧
      rR 2 = .ptr (tkAddr (tag eR.first))) :
    ∃ s1, (readWindowSc g).exec s = some s1 ∧
      s1.heap = s.heap ∧
      s1.reg g.rPrevCh = Option.elim prev? .nil (fun e => .ptr e.addr) ∧
      s1.reg g.rNextCh = Option.elim next? .nil (fun e => .ptr e.addr) ∧
      s1.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr) ∧
      s1.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr) ∧
      s1.reg g.rLeftTk = Option.elim leftEs.getLast? .nil (fun e => .ptr (tkAddr (tag e.last))) ∧
      s1.reg g.rRightTk = Option.elim rightEs.head? .nil (fun e => .ptr (tkAddr (tag e.first))) ∧
      (∀ reg : Fin R, reg ≠ g.rPrevCh → reg ≠ g.rNextCh → reg ≠ g.rLeftOut → reg ≠ g.rRightOut →
        reg ≠ g.rLeftTk → reg ≠ g.rRightTk → s1.reg reg = s.reg reg) := by
  let prevW : Word := Option.elim prev? .nil (fun e => .ptr e.addr)
  let nextW : Word := Option.elim next? .nil (fun e => .ptr e.addr)
  let leftOut : Word := Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr)
  let rightOut : Word := Option.elim rightEs.head? .nil (fun e => .ptr e.addr)
  let leftTk : Word := Option.elim leftEs.getLast? .nil (fun e => .ptr (tkAddr (tag e.last)))
  let rightTk : Word := Option.elim rightEs.head? .nil (fun e => .ptr (tkAddr (tag e.first)))
  let s1 := (s.put g.rPrevCh prevW).put g.rNextCh nextW
  have ev1 : (ops [.read g.rCenterCh 4 g.rPrevCh, .read g.rCenterCh 5 g.rNextCh] : Script R 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hcur, hrdC, hrC4, hrC5,
      Function.update_of_ne (g.ne (by decide : (13 : Fin 45) ≠ 12)), prevW, nextW, s1]
  have hs1Prev : s1.reg g.rPrevCh = prevW := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 14))]
  have hs1Next : s1.reg g.rNextCh = nextW := Function.update_self ..
  have hs1Nil : s1.reg g.rNil = .nil := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 14)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 12)), hnil]
  let leftBr : Script R 12 :=
    .branch (.equal g.rPrevCh g.rNil)
      (ops [.assignment (.clear g.rLeftOut), .assignment (.clear g.rLeftTk)])
      (.seq (ops [.read g.rPrevCh 4 g.rLeftOut])
        (.branch (.equal g.rLeftOut g.rNil)
          (ops [.assignment (.clear g.rLeftTk)])
          (ops [.read g.rLeftOut 3 g.rLeftTk])))
  let s2 := (s1.put g.rLeftOut leftOut).put g.rLeftTk leftTk
  have ev2 : leftBr.exec s1 = some s2 := by
    cases hP : prev? with
    | none =>
      have hLnil : leftEs = [] := hprevNil hP
      have hcmp : (Comparison.equal g.rPrevCh g.rNil).target s1 = some true := by
        simp [Comparison.target, hs1Prev, prevW, hP, hs1Nil]
      dsimp only [leftBr]; rw [Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s2, leftOut, leftTk, hLnil]
    | some eP =>
      obtain ⟨rP, rdP, rP4⟩ := hrdP eP hP
      have hcmp : (Comparison.equal g.rPrevCh g.rNil).target s1 = some false := by
        simp [Comparison.target, hs1Prev, prevW, hP, hs1Nil]
      dsimp only [leftBr]; rw [Script.exec, hcmp, Script.exec]
      have ev2a : (ops [.read g.rPrevCh 4 g.rLeftOut] : Script R 12).exec s1 = some (s1.put g.rLeftOut leftOut) := by
        have hlk : s1.heap.lookup eP.addr = some rP := rdP
        simp [ops, Script.exec, Atom.exec, Store.put, hs1Prev, prevW, hP, hlk, rP4, leftOut]
      rw [ev2a, Option.bind_some]
      cases hL : leftEs.getLast? with
      | none =>
        have hcmp2 : (Comparison.equal g.rLeftOut g.rNil).target (s1.put g.rLeftOut leftOut) = some true := by
          simp [Comparison.target, Store.put, leftOut, hL,
            Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 15)), hs1Nil]
        simp only [Script.exec, hcmp2, Option.bind_some, ↓reduceIte, Bool.false_eq_true]
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s2, leftTk, hL]
      | some eL =>
        obtain ⟨rL, rdL, rL3⟩ := hrdL eL hL
        have hcmp2 : (Comparison.equal g.rLeftOut g.rNil).target (s1.put g.rLeftOut leftOut) = some false := by
          simp [Comparison.target, Store.put, leftOut, hL,
            Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 15)), hs1Nil]
        simp only [Script.exec, hcmp2, Option.bind_some, ↓reduceIte, Bool.false_eq_true]
        have hlk : s1.heap.lookup eL.addr = some rL := rdL
        simp [ops, Script.exec, Atom.exec, Store.put, leftOut, hL, hlk, rL3, s2, leftTk]
  let rightBr : Script R 12 :=
    .branch (.equal g.rNextCh g.rNil)
      (ops [.assignment (.clear g.rRightOut), .assignment (.clear g.rRightTk)])
      (.seq (ops [.read g.rNextCh 5 g.rRightOut])
        (.branch (.equal g.rRightOut g.rNil)
          (ops [.assignment (.clear g.rRightTk)])
          (ops [.read g.rRightOut 2 g.rRightTk])))
  have hs2Next : s2.reg g.rNextCh = nextW := by
    simp [s2, Store.put, Function.update_of_ne (g.ne (by decide : (14 : Fin 45) ≠ 24)),
      Function.update_of_ne (g.ne (by decide : (14 : Fin 45) ≠ 15)), hs1Next]
  have hs2Nil : s2.reg g.rNil = .nil := by
    simp [s2, Store.put, Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 24)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 15)), hs1Nil]
  let s3 := (s2.put g.rRightOut rightOut).put g.rRightTk rightTk
  have ev3 : rightBr.exec s2 = some s3 := by
    cases hN : next? with
    | none =>
      have hRnil : rightEs = [] := hnextNil hN
      have hcmp : (Comparison.equal g.rNextCh g.rNil).target s2 = some true := by
        simp [Comparison.target, hs2Next, nextW, hN, hs2Nil]
      dsimp only [rightBr]; rw [Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s3, rightOut, rightTk, hRnil]
    | some eN =>
      obtain ⟨rN, rdN, rN5⟩ := hrdN eN hN
      have hcmp : (Comparison.equal g.rNextCh g.rNil).target s2 = some false := by
        simp [Comparison.target, hs2Next, nextW, hN, hs2Nil]
      dsimp only [rightBr]; rw [Script.exec, hcmp, Script.exec]
      have ev3a : (ops [.read g.rNextCh 5 g.rRightOut] : Script R 12).exec s2 = some (s2.put g.rRightOut rightOut) := by
        have hlk : s2.heap.lookup eN.addr = some rN := rdN
        simp [ops, Script.exec, Atom.exec, Store.put, hs2Next, nextW, hN, hlk, rN5, rightOut]
      rw [ev3a, Option.bind_some]
      cases hR : rightEs.head? with
      | none =>
        have hcmp2 : (Comparison.equal g.rRightOut g.rNil).target (s2.put g.rRightOut rightOut) = some true := by
          simp [Comparison.target, Store.put, rightOut, hR,
            Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 16)), hs2Nil]
        simp only [Script.exec, hcmp2, Option.bind_some, ↓reduceIte, Bool.false_eq_true]
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s3, rightTk, hR]
      | some eR =>
        obtain ⟨rR, rdR, rR2⟩ := hrdR eR hR
        have hcmp2 : (Comparison.equal g.rRightOut g.rNil).target (s2.put g.rRightOut rightOut) = some false := by
          simp [Comparison.target, Store.put, rightOut, hR,
            Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 16)), hs2Nil]
        simp only [Script.exec, hcmp2, Option.bind_some, ↓reduceIte, Bool.false_eq_true]
        have hlk : s2.heap.lookup eR.addr = some rR := rdR
        simp [ops, Script.exec, Atom.exec, Store.put, rightOut, hR, hlk, rR2, s3, rightTk]
  refine ⟨s3, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((ops [.read g.rCenterCh 4 g.rPrevCh, .read g.rCenterCh 5 g.rNextCh] : Script R 12).seq
      (leftBr.seq rightBr)).exec s) = some s3
    simp [Script.exec, ev1, ev2, ev3]
  · simp [s3, s2, Store.put, Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 25)),
      Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 16)),
      Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 24)),
      Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 15)), hs1Prev, prevW]
  · simp [s3, Store.put, Function.update_of_ne (g.ne (by decide : (14 : Fin 45) ≠ 25)),
      Function.update_of_ne (g.ne (by decide : (14 : Fin 45) ≠ 16)), hs2Next, nextW]
  · simp [s3, s2, Store.put, Function.update_of_ne (g.ne (by decide : (15 : Fin 45) ≠ 25)),
      Function.update_of_ne (g.ne (by decide : (15 : Fin 45) ≠ 16)),
      Function.update_of_ne (g.ne (by decide : (15 : Fin 45) ≠ 24)), leftOut]
  · simp [s3, Store.put, Function.update_of_ne (g.ne (by decide : (16 : Fin 45) ≠ 25)), rightOut]
  · simp [s3, s2, Store.put, Function.update_of_ne (g.ne (by decide : (24 : Fin 45) ≠ 25)),
      Function.update_of_ne (g.ne (by decide : (24 : Fin 45) ≠ 16)), leftTk]
  · simp [s3, Store.put, rightTk]
  · intro reg h12 h14 h15 h16 h24 h25
    simp [s3, s2, s1, Store.put, Function.update_of_ne h25, Function.update_of_ne h16,
      Function.update_of_ne h24, Function.update_of_ne h15, Function.update_of_ne h14, Function.update_of_ne h12]

/-- Delete `prev?` (if non-nil), `center`, and `next?` (if non-nil) from `g.rRbRoot`. -/
def deleteWindowRB12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  .seq g.rT0 (.branch (.equal g.rPrevCh g.rNil) (Routine.skip R 12) (rbDeleteCall12 g g.rPrevCh))
    (.seq g.rT0 (rbDeleteCall12 g g.rCenterCh)
      (.branch (.equal g.rNextCh g.rNil) (Routine.skip R 12) (rbDeleteCall12 g g.rNextCh)))

private theorem deleteOneOptRB12_runs {R : ℕ} (g : ChunkRegs R) {rCh : Fin R}
    (hChNotBank : ∀ i : Fin 17, g.rbBank i ≠ rCh)
    {esAll L Rlist : List ChunkEntry} {opt : Option ChunkEntry} {rbTree : Tree}
    (s : PointerMachine.Store R 12) {rbRows payload frame : Rows 12}
    (hheap : s.heap = rbRows ∪ payload ∪ frame)
    (hdisRP : rbRows.Disjoint payload) (hdisRF : rbRows.Disjoint frame) (hdisPF : payload.Disjoint frame)
    (hrbK : rbRows.keys = names rbTree) (hst : Stored (Barrier.projectN 8 rbRows) rbTree)
    (hsep : Separate rbTree) (href : References (esAll.map ChunkEntry.addr).toFinset rbTree)
    (hdisIds : Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree)) (hen : ExtraNil4 rbRows)
    (hidsSub : (esAll.map ChunkEntry.addr).toFinset ⊆ payload.keys)
    (htab : Table (Barrier.projectN 8 payload) (esAll.map ChunkEntry.addr).toFinset (chKey esAll))
    (hc4P : Closed4 (rbRows.keys ∪ payload.keys) payload)
    (hwf : (contents id rbTree).WF (compareOn (chKey esAll)))
    (htoL : (contents id rbTree).toList = (L ++ opt.toList ++ Rlist).map (fun e => Word.ptr e.addr))
    (hoptSub : ∀ e ∈ opt, e ∈ esAll)
    (hrb : s.reg g.rRbRoot = root rbTree)
    (hch : s.reg rCh = Option.elim opt .nil (fun e => .ptr e.addr))
    (hnil : s.reg g.rNil = .nil) :
    ∃ u rbRows' rbTree' work,
      (Routine.branch (.equal rCh g.rNil) (Routine.skip R 12) (rbDeleteCall12 g rCh)).Runs s u work (s.size + 1) ∧
      work ≤ deletionRate * (rbTree.depth + 1) + 48 ∧
      u.size ≤ s.size ∧
      u.reg g.rRbRoot = root rbTree' ∧
      u.heap = rbRows' ∪ payload ∪ frame ∧
      rbRows'.Disjoint payload ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names rbTree' ∧ Stored (Barrier.projectN 8 rbRows') rbTree' ∧
      Separate rbTree' ∧ References (esAll.map ChunkEntry.addr).toFinset rbTree' ∧
      Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree') ∧ ExtraNil4 rbRows' ∧
      (contents id rbTree').WF (compareOn (chKey esAll)) ∧
      (contents id rbTree').toList = (L ++ Rlist).map (fun e => Word.ptr e.addr) ∧
      (∀ reg : Fin R, reg ≠ g.rRbRoot → (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  cases opt with
  | none =>
    have hbr : (Comparison.equal rCh g.rNil).target s = some true := by simp [Comparison.target, hch, hnil]
    have hrun := Routine.branch_runs (P := Routine.skip R 12) (Q := rbDeleteCall12 g rCh) hbr (Routine.skip_runs s)
    exact ⟨s, rbRows, rbTree, 1, hrun.mono le_rfl (by omega), by omega, le_rfl, hrb, hheap,
      hdisRP, hdisRF, hrbK, hst, hsep, href, hdisIds, hen, hwf, by simpa using htoL, fun _ _ _ => rfl⟩
  | some e =>
    have hbr : (Comparison.equal rCh g.rNil).target s = some false := by simp [Comparison.target, hch, hnil]
    have haIn : e.addr ∈ (esAll.map ChunkEntry.addr).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (hoptSub e rfl))
    obtain ⟨u, rbRows', stepD, huRb, huHeap, hdis1P, hdis1F, hrbK1, hst1, hsep1, href1, hdisIds1, hen1, huKeep⟩ :=
      rbDeleteCall12_runs g hChNotBank s hheap hdisRP hdisRF hdisPF hrbK hst hsep href hdisIds hen
        hidsSub htab hc4P hrb hch haIn
    let rbTree' := erased rbTree (chKey esAll (.ptr e.addr)) (chKey esAll)
    have hcont : contents id rbTree' = (contents id rbTree).erase (fun b => compare (chKey esAll (.ptr e.addr)) (chKey esAll b)) :=
      contents_erased id (chKey esAll) (chKey esAll (.ptr e.addr)) rbTree
    have htoL' : (contents id rbTree).toList = L.map (fun x => Word.ptr x.addr) ++
        Word.ptr e.addr :: Rlist.map (fun x => Word.ptr x.addr) := by
      simpa [List.map_append] using htoL
    obtain ⟨hwf1, htoL1⟩ := rb_toList_erase hwf htoL'
    rw [← hcont] at hwf1 htoL1
    have htoL1' : (contents id rbTree').toList = (L ++ Rlist).map (fun x => Word.ptr x.addr) := by
      simpa [List.map_append] using htoL1
    have hszRb : rbRows'.keys.card ≤ rbRows.keys.card := by
      rw [hrbK1, hrbK, names_card_eq_size hsep1, names_card_eq_size hsep,
        ← PrimaryRBTree.contents_size id rbTree', ← PrimaryRBTree.contents_size id rbTree,
        RBNode.size_eq, RBNode.size_eq, htoL1', htoL]
      simp [List.length_map, List.length_append]
    have huSz : u.size ≤ s.size := by
      unfold PointerMachine.Store.size
      rw [huHeap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdis1F, hdisPF⟩), rows_union_card hdis1P,
        hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisRF, hdisPF⟩), rows_union_card hdisRP]
      omega
    have hrun := Routine.branch_runs (P := Routine.skip R 12) hbr stepD
    exact ⟨u, rbRows', rbTree', _, hrun.mono le_rfl (by omega), by omega, huSz, huRb, huHeap,
      hdis1P, hdis1F, hrbK1, hst1, hsep1, href1, hdisIds1, hen1, hwf1, htoL1', huKeep⟩

private theorem rb_depth_le_of_toList' {t : Tree} {k : Word → ℝ} {xs : List Word} {n : ℕ}
    (hwf : (contents id t).WF (compareOn k)) (htoL : (contents id t).toList = xs) (hle : xs.length ≤ n) :
    t.depth ≤ 2 * Nat.log2 (n + 1) + 2 := by
  have hd := rb_depth_bound (t := t) hwf
  have hsz : t.size = xs.length := by rw [← PrimaryRBTree.contents_size id t, RBNode.size_eq, htoL]
  rw [hsz] at hd
  have hlog : Nat.log2 (xs.length + 1) ≤ Nat.log2 (n + 1) :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  omega

/-- Part A: locate the containing chunk via `rbLowerBound12`, read its 3-chunk window
and outer boundary tickets, and remove the `≤ 3` retired chunks from the RB-tree. -/
def locateAndDeleteWindow12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  let prepLB : Script R 12 := ops [.read g.rTgtTk 0 g.rKey, .assignment (.copy g.rRbRoot g.rCurCh)]
  .seq g.rT0 (prepLB.code g.rT0)
    (.seq g.rT0 (rbLowerBound12 g.rCurCh g.rCenterCh g.rKey g.rNil (g.reg 26) (g.reg 27) g.rFlag g.rT0)
      (.seq g.rT0 ((readWindowSc g).code g.rT0)
        (deleteWindowRB12 g)))

theorem locateAndDeleteWindow12_runs {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {rbRows chRows ptRows tickets restFrame : Rows 12}
    {rbTree : Tree} {es leftEs rightEs : List ChunkEntry}
    {prev? next? : Option ChunkEntry} {eC : ChunkEntry} {p : Point}
    (heq : es = leftEs ++ (prev?.toList ++ [eC] ++ next?.toList) ++ rightEs)
    (hprevNil : prev? = none → leftEs = []) (hnextNil : next? = none → rightEs = [])
    (hpIn : p ∈ eC.pts)
    (hord : ((es.flatMap ChunkEntry.pts).map Prod.fst).Pairwise (· < ·))
    (hheap : s.heap = rbRows ∪ (chRows ∪ ptRows ∪ tickets) ∪ restFrame)
    (hdisR_Pay : rbRows.Disjoint (chRows ∪ ptRows ∪ tickets))
    (hdisR_F : rbRows.Disjoint restFrame) (hdisPay_F : (chRows ∪ ptRows ∪ tickets).Disjoint restFrame)
    (hdisCh_T : chRows.Disjoint tickets) (hdisPt_T : ptRows.Disjoint tickets)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg g.rDllH) (s.reg g.rDllT) es)
    (htk : ∀ e ∈ es, ∀ q ∈ e.pts, tkAddr (tag q) ∈ tickets.keys)
    (hcl6 : Closed6 tickets.keys tickets)
    (htkP : PointAt12 tickets (tkAddr (tag p)) (Row.ofPoint tag p))
    (hrbK : rbRows.keys = names rbTree) (hst : Stored (Barrier.projectN 8 rbRows) rbTree)
    (hsep : Separate rbTree) (hen : ExtraNil4 rbRows)
    (href : References (es.map ChunkEntry.addr).toFinset rbTree)
    (hdisIds : Disjoint (es.map ChunkEntry.addr).toFinset (names rbTree))
    (hwf : (contents id rbTree).WF (compareOn (chKey es)))
    (htoL : (contents id rbTree).toList = es.map (fun e => Word.ptr e.addr))
    (hrb : s.reg g.rRbRoot = root rbTree)
    (htgt : s.reg g.rTgtTk = .ptr (tkAddr (tag p))) (hnil : s.reg g.rNil = .nil) :
    let retiredEs := prev?.toList ++ [eC] ++ next?.toList
    let leftOut := Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr)
    let rightOut := Option.elim rightEs.head? .nil (fun e => .ptr e.addr)
    ∃ u rbRows3 rbTree3 work
      chL chRet chR ptL ptRet ptR headL tailL headRet tailRet headR tailR,
      (locateAndDeleteWindow12 g).Runs s u work (s.size + 1) ∧
      work ≤ (3 * deletionRate + 22) * (2 * Nat.log2 (es.length + 1) + 3) + 190 ∧
      u.size ≤ s.size ∧
      u.heap = rbRows3 ∪ (chRows ∪ ptRows ∪ tickets) ∪ restFrame ∧
      rbRows3.Disjoint (chRows ∪ ptRows ∪ tickets) ∧ rbRows3.Disjoint restFrame ∧
      rbRows3.keys = names rbTree3 ∧ Stored (Barrier.projectN 8 rbRows3) rbTree3 ∧
      Separate rbTree3 ∧ ExtraNil4 rbRows3 ∧
      References ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset rbTree3 ∧
      Disjoint ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset (names rbTree3) ∧
      (contents id rbTree3).WF (compareOn (chKey es)) ∧
      (contents id rbTree3).toList = (leftEs ++ rightEs).map (fun e => Word.ptr e.addr) ∧
      u.reg g.rRbRoot = root rbTree3 ∧
      u.reg g.rPrevCh = Option.elim prev? .nil (fun e => .ptr e.addr) ∧
      u.reg g.rCenterCh = .ptr eC.addr ∧
      u.reg g.rNextCh = Option.elim next? .nil (fun e => .ptr e.addr) ∧
      u.reg g.rLeftOut = leftOut ∧
      u.reg g.rRightOut = rightOut ∧
      u.reg g.rLeftTk = Option.elim leftEs.getLast? .nil (fun e => .ptr (tkAddr (tag e.last))) ∧
      u.reg g.rRightTk = Option.elim rightEs.head? .nil (fun e => .ptr (tkAddr (tag e.first))) ∧
      chRows = chL ∪ chRet ∪ chR ∧
      chL.Disjoint chRet ∧ chL.Disjoint chR ∧ chRet.Disjoint chR ∧
      ptRows = ptL ∪ ptRet ∪ ptR ∧
      ptL.Disjoint ptRet ∧ ptL.Disjoint ptR ∧ ptRet.Disjoint ptR ∧
      ChunkDLL12 tkAddr tag chL ptL .nil headRet headL tailL leftEs ∧
      ChunkDLL12 tkAddr tag chRet ptRet leftOut rightOut headRet tailRet retiredEs ∧
      ChunkDLL12 tkAddr tag chR ptR tailRet .nil headR tailR rightEs ∧
      (leftEs ≠ [] → u.reg g.rDllH = headL) ∧
      (rightEs ≠ [] → u.reg g.rDllT = tailR) ∧
      headRet = (if prev?.isSome then u.reg g.rPrevCh else .ptr eC.addr) ∧
      (∀ reg : Fin R, reg ≠ g.rRbRoot → reg ≠ g.rPrevCh → reg ≠ g.rCenterCh → reg ≠ g.rNextCh →
        reg ≠ g.rLeftOut → reg ≠ g.rRightOut → reg ≠ g.rCurCh → reg ≠ g.rKey →
        reg ≠ g.rLeftTk → reg ≠ g.rRightTk → reg ≠ g.rFlag → reg ≠ g.rT0 →
        (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  intro retiredEs leftOut rightOut
  let payload := chRows ∪ ptRows ∪ tickets
  obtain ⟨hidsSub, htabPay, hc4P⟩ := payload_closed4_table (rbRows := rbRows) hdll htk hcl6
  -- Step 1: `prepLB` + `rbLowerBound12`
  obtain ⟨tkRow, rdTk, htk0, _⟩ := htkP
  have hmemTk : tkAddr (tag p) ∈ tickets := Finmap.mem_of_lookup_eq_some rdTk
  have hnotRbTk : tkAddr (tag p) ∉ rbRows := fun m => hdisR_Pay _ m (Finmap.mem_union.mpr (.inr hmemTk))
  have hnotCPTk : tkAddr (tag p) ∉ chRows ∪ ptRows := fun m =>
    (Finmap.mem_union.mp m).elim (fun h1 => hdisCh_T _ h1 hmemTk) (fun h2 => hdisPt_T _ h2 hmemTk)
  have hlkTkS : s.heap.lookup (tkAddr (tag p)) = some tkRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hmemTk)))),
      Finmap.lookup_union_right hnotRbTk, Finmap.lookup_union_right hnotCPTk, rdTk]
  let prepLB : Script R 12 := ops [.read g.rTgtTk 0 g.rKey, .assignment (.copy g.rRbRoot g.rCurCh)]
  let s1 := (s.put g.rKey (.scalar p.1)).put g.rCurCh (root rbTree)
  have ev1 : prepLB.exec s = some s1 := by
    simp [prepLB, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, htgt, hlkTkS, htk0,
      Function.update_of_ne (g.ne (by decide : (0 : Fin 45) ≠ 23)), hrb, s1, Row.ofPoint]
  have step1 := (prepLB.sound g.rT0 ev1).1
  have hcost1 : prepLB.cost ≤ 4 := by simp [prepLB, ops, Script.cost]
  have hstS1 : Stored (Barrier.projectN 8 s1.heap) rbTree := hst.mono fun i hi => by
    have hm : i ∈ rbRows := Finmap.mem_keys.mp (hrbK.symm ▸ hi)
    change (Barrier.projectN 8 s.heap).lookup i = _
    rw [Barrier.projectN_lookup, hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm)),
      Finmap.lookup_union_left hm, ← Barrier.projectN_lookup]
  have htabS1 : Table (Barrier.projectN 8 s1.heap) (es.map ChunkEntry.addr).toFinset (chKey es) := by
    intro a ha
    obtain ⟨w, rd, h0⟩ := htabPay a ha
    have hmP : a ∈ payload := Finmap.mem_keys.mp (hidsSub ha)
    have hnR : a ∉ rbRows := fun m => hdisR_Pay a m hmP
    refine ⟨w, ?_, h0⟩
    change (Barrier.projectN 8 s.heap).lookup a = some w
    rw [Barrier.projectN_lookup, hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmP)),
      Finmap.lookup_union_right hnR, ← Barrier.projectN_lookup]
    exact rd
  have hdistLB : [g.rCurCh, g.rCenterCh, g.rKey, g.rNil, g.reg 26, g.reg 27, g.rFlag, g.rT0].Nodup := by
    simp [List.nodup_cons, g.ne (by decide : (21 : Fin 45) ≠ 13), g.ne (by decide : (21 : Fin 45) ≠ 23),
      g.ne (by decide : (21 : Fin 45) ≠ 4), g.ne (by decide : (21 : Fin 45) ≠ 26), g.ne (by decide : (21 : Fin 45) ≠ 27),
      g.ne (by decide : (21 : Fin 45) ≠ 43), g.ne (by decide : (21 : Fin 45) ≠ 44),
      g.ne (by decide : (13 : Fin 45) ≠ 23), g.ne (by decide : (13 : Fin 45) ≠ 4),
      g.ne (by decide : (13 : Fin 45) ≠ 26), g.ne (by decide : (13 : Fin 45) ≠ 27),
      g.ne (by decide : (13 : Fin 45) ≠ 43), g.ne (by decide : (13 : Fin 45) ≠ 44),
      g.ne (by decide : (23 : Fin 45) ≠ 4), g.ne (by decide : (23 : Fin 45) ≠ 26),
      g.ne (by decide : (23 : Fin 45) ≠ 27), g.ne (by decide : (23 : Fin 45) ≠ 43),
      g.ne (by decide : (23 : Fin 45) ≠ 44), g.ne (by decide : (4 : Fin 45) ≠ 26),
      g.ne (by decide : (4 : Fin 45) ≠ 27), g.ne (by decide : (4 : Fin 45) ≠ 43),
      g.ne (by decide : (4 : Fin 45) ≠ 44), g.ne (by decide : (26 : Fin 45) ≠ 27),
      g.ne (by decide : (26 : Fin 45) ≠ 43), g.ne (by decide : (26 : Fin 45) ≠ 44),
      g.ne (by decide : (27 : Fin 45) ≠ 43), g.ne (by decide : (27 : Fin 45) ≠ 44),
      g.ne (by decide : (43 : Fin 45) ≠ 44)]
  have hs1Cur : s1.reg g.rCurCh = root rbTree := Function.update_self ..
  have hs1Key : s1.reg g.rKey = .scalar p.1 := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (23 : Fin 45) ≠ 21))]
  have hs1Nil : s1.reg g.rNil = .nil := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 23)), hnil]
  obtain ⟨s2, wLB, step2, hwLB, hs2HeapRaw, hs2CenterRaw, hs2Keep⟩ :=
    rbLowerBound12_runs hdistLB rbTree s1 hstS1 href htabS1 hs1Cur hs1Key hs1Nil
  have hhit : rbLowerBoundFn (chKey es) p.1 rbTree none = some (.ptr eC.addr) :=
    rbLowerBound_hit hdll.keys_eq.2.1 hord hwf.out.1 htoL
      (L := leftEs ++ prev?.toList) (R := next?.toList ++ rightEs)
      (by simpa [List.append_assoc] using heq) hpIn
  have hs2Center : s2.reg g.rCenterCh = .ptr eC.addr := by simpa [hhit] using hs2CenterRaw
  have hs2Heap : s2.heap = s.heap := hs2HeapRaw
  -- Step 2: `chunkDLL_split3` + `readWindowSc`
  obtain ⟨chL, chRet, chR, ptL, ptRet, ptR, headL, tailL, headRet, tailRet, headR, tailR, rC,
    hchAll, hdisL_Ret, hdisL_R, hdisRet_R, hptAll, hdisPtL_Ret, hdisPtL_R, hdisPtRet_R,
    hdllL, hdllRet, hdllR, hdllH_eq, hdllT_eq, hheadRetEq,
    hrdC, hrC4, hrC5, hrdP, hrdL, hrdN, hrdR⟩ :=
    chunkDLL_split3 hprevNil hnextNil (heq ▸ hdll)
  have liftChS2 : ∀ i r, chRows.lookup i = some r → s2.heap.lookup i = some r := fun i r rd => by
    have hmC : i ∈ chRows := Finmap.mem_of_lookup_eq_some rd
    have hmP : i ∈ payload := Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hmC)))
    have hnR : i ∉ rbRows := fun m => hdisR_Pay i m hmP
    rw [hs2Heap, hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmP)),
      Finmap.lookup_union_right hnR,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmC)), Finmap.lookup_union_left hmC, rd]
  have hs2Nil : s2.reg g.rNil = .nil :=
    (hs2Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs1Nil
  obtain ⟨s3, ev3, hs3HeapRaw, hs3Prev, hs3Next, hs3LOut, hs3ROut, hs3LTk, hs3RTk, hs3Keep⟩ :=
    readWindowSc_exec g s2 hprevNil hnextNil hs2Center hs2Nil (liftChS2 _ _ hrdC) hrC4 hrC5
      (fun eP hP => let ⟨r, rd, f4⟩ := hrdP eP hP; ⟨r, liftChS2 _ _ rd, f4⟩)
      (fun eL hL => let ⟨r, rd, f3⟩ := hrdL eL hL; ⟨r, liftChS2 _ _ rd, f3⟩)
      (fun eN hN => let ⟨r, rd, f5⟩ := hrdN eN hN; ⟨r, liftChS2 _ _ rd, f5⟩)
      (fun eR hR => let ⟨r, rd, f2⟩ := hrdR eR hR; ⟨r, liftChS2 _ _ rd, f2⟩)
  have step3 := ((readWindowSc g).sound g.rT0 ev3).1
  have hcost3 := readWindowSc_cost g
  have hs3Heap : s3.heap = rbRows ∪ payload ∪ restFrame := hs3HeapRaw.trans (hs2Heap.trans hheap)
  have hs3KeepBase : ∀ reg : Fin R, reg ≠ g.rPrevCh → reg ≠ g.rCenterCh → reg ≠ g.rNextCh →
      reg ≠ g.rLeftOut → reg ≠ g.rRightOut → reg ≠ g.rCurCh → reg ≠ g.rKey →
      reg ≠ g.rLeftTk → reg ≠ g.rRightTk → reg ≠ g.rFlag → reg ≠ g.reg 26 → reg ≠ g.reg 27 →
      s3.reg reg = s.reg reg := by
    intro reg h12 h13 h14 h15 h16 h21 h23 h24 h25 h43 h26 h27
    rw [hs3Keep reg h12 h14 h15 h16 h24 h25, hs2Keep reg h21 h13 h26 h27 h43]
    exact (Function.update_of_ne h21 ..).trans (Function.update_of_ne h23 ..)
  have hs3Rb : s3.reg g.rRbRoot = root rbTree :=
    (hs3KeepBase g.rRbRoot (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hrb
  have hs3Center : s3.reg g.rCenterCh = .ptr eC.addr :=
    (hs3Keep g.rCenterCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide))).trans hs2Center
  have hs3Nil : s3.reg g.rNil = .nil :=
    (hs3Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide))).trans hs2Nil
  -- Step 3: `deleteWindowRB12` (`prev?`, `eC`, `next?`)
  have htoL3 : (contents id rbTree).toList =
      (leftEs ++ prev?.toList ++ (eC :: next?.toList ++ rightEs)).map (fun e => Word.ptr e.addr) := by
    rw [htoL, heq]; simp [List.append_assoc]
  have hprevSub : ∀ e ∈ prev?, e ∈ es := fun e he => by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by simpa using he))))
  obtain ⟨s4, rb4, rbTree4, wD1, step4a, hwD1, hs4Sz, hs4Rb, hs4Heap, hdis4P, hdis4F, hrbK4, hst4, hsep4,
      href4, hdisIds4, hen4, hwf4, htoL4, hs4Keep⟩ :=
    deleteOneOptRB12_runs g (fun i => g.rbBank_ne_of_lt26 i 12 (by decide)) s3 hs3Heap hdisR_Pay hdisR_F hdisPay_F
      hrbK hst hsep href hdisIds hen hidsSub htabPay hc4P hwf htoL3 hprevSub hs3Rb hs3Prev hs3Nil
  obtain ⟨_, _, hc4P4⟩ := payload_closed4_table (rbRows := rb4) hdll htk hcl6
  have heCIn : eC.addr ∈ (es.map ChunkEntry.addr).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (heq ▸ List.mem_append_left _ (List.mem_append_right _ (by simp))))
  have hs4Center : s4.reg g.rCenterCh = .ptr eC.addr :=
    (hs4Keep g.rCenterCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 13 (by decide)).symm)).trans hs3Center
  obtain ⟨s5, rb5, step4b, hs5Rb, hs5Heap, hdis5P, hdis5F, hrbK5, hst5, hsep5, href5, hdisIds5, hen5, hs5Keep⟩ :=
    rbDeleteCall12_runs g (fun i => g.rbBank_ne_of_lt26 i 13 (by decide)) s4 hs4Heap hdis4P hdis4F hdisPay_F
      hrbK4 hst4 hsep4 href4 hdisIds4 hen4 hidsSub htabPay hc4P4 hs4Rb hs4Center heCIn
  let rbTree5 := erased rbTree4 (chKey es (.ptr eC.addr)) (chKey es)
  have hcont5 : contents id rbTree5 =
      (contents id rbTree4).erase (fun b => compare (chKey es (.ptr eC.addr)) (chKey es b)) :=
    contents_erased id (chKey es) (chKey es (.ptr eC.addr)) rbTree4
  obtain ⟨hwf5, htoL5Raw⟩ := rb_toList_erase hwf4 (by simpa [List.map_append] using htoL4)
  rw [← hcont5] at hwf5 htoL5Raw
  have htoL5 : (contents id rbTree5).toList = (leftEs ++ next?.toList ++ rightEs).map (fun e => Word.ptr e.addr) := by
    simpa [List.map_append, List.append_assoc] using htoL5Raw
  have hszRb5 : rb5.keys.card ≤ rb4.keys.card := by
    rw [hrbK5, hrbK4, names_card_eq_size hsep5, names_card_eq_size hsep4,
      ← PrimaryRBTree.contents_size id rbTree5, ← PrimaryRBTree.contents_size id rbTree4,
      RBNode.size_eq, RBNode.size_eq, htoL5, htoL4]
    simp [List.length_map, List.length_append]
  have hs5Sz : s5.size ≤ s4.size := by
    unfold PointerMachine.Store.size
    rw [hs5Heap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdis5F, hdisPay_F⟩), rows_union_card hdis5P,
      hs4Heap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdis4F, hdisPay_F⟩), rows_union_card hdis4P]
    omega
  obtain ⟨_, _, hc4P5⟩ := payload_closed4_table (rbRows := rb5) hdll htk hcl6
  have hnextSub : ∀ e ∈ next?, e ∈ es := fun e he => by
    rw [heq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (by simpa using he)))
  have hs5Next : s5.reg g.rNextCh = Option.elim next? .nil (fun e => .ptr e.addr) :=
    (hs5Keep g.rNextCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 14 (by decide)).symm)).trans
      ((hs4Keep g.rNextCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 14 (by decide)).symm)).trans hs3Next)
  have hs5Nil : s5.reg g.rNil = .nil :=
    (hs5Keep g.rNil (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans
      ((hs4Keep g.rNil (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans hs3Nil)
  obtain ⟨s6, rb6, rbTree6, wD3, step4c, hwD3, hs6Sz, hs6Rb, hs6Heap, hdis6P, hdis6F, hrbK6, hst6, hsep6,
      _, hdisIds6, hen6, hwf6, htoL6, hs6Keep⟩ :=
    deleteOneOptRB12_runs g (fun i => g.rbBank_ne_of_lt26 i 14 (by decide)) s5 hs5Heap hdis5P hdis5F hdisPay_F
      hrbK5 hst5 hsep5 href5 hdisIds5 hen5 hidsSub htabPay hc4P5 hwf5 htoL5 hnextSub hs5Rb hs5Next hs5Nil
  have step4 : (deleteWindowRB12 g).Runs s3 s6 _ _ :=
    Routine.seq_runs g.rT0 step4a (Routine.seq_runs g.rT0 step4b step4c)
  have hfull : (locateAndDeleteWindow12 g).Runs s s6 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2 (Routine.seq_runs g.rT0 step3 step4))
  -- Depth & work bounds
  have hdep0 : rbTree.depth ≤ 2 * Nat.log2 (es.length + 1) + 2 :=
    rb_depth_le_of_toList' hwf htoL (by simp)
  have hdep4 : rbTree4.depth ≤ 2 * Nat.log2 (es.length + 1) + 2 :=
    rb_depth_le_of_toList' hwf4 htoL4 (by rw [heq]; simp [List.length_map, List.length_append])
  have hdep5 : rbTree5.depth ≤ 2 * Nat.log2 (es.length + 1) + 2 :=
    rb_depth_le_of_toList' hwf5 htoL5 (by rw [heq]; simp [List.length_map, List.length_append]; omega)
  have hmul1 : deletionRate * (rbTree.depth + 1) ≤ deletionRate * (2 * Nat.log2 (es.length + 1) + 3) :=
    Nat.mul_le_mul_left deletionRate (by omega)
  have hmul2 : deletionRate * (rbTree4.depth + 1) ≤ deletionRate * (2 * Nat.log2 (es.length + 1) + 3) :=
    Nat.mul_le_mul_left deletionRate (by omega)
  have hmul3 : deletionRate * (rbTree5.depth + 1) ≤ deletionRate * (2 * Nat.log2 (es.length + 1) + 3) :=
    Nat.mul_le_mul_left deletionRate (by omega)
  have hmulLB : 22 * rbTree.depth ≤ 22 * (2 * Nat.log2 (es.length + 1) + 3) :=
    Nat.mul_le_mul_left 22 (by omega)
  have hs6Keep3 : ∀ reg : Fin R, reg ≠ g.rRbRoot → (∀ i : Fin 17, reg ≠ g.rbBank i) → s6.reg reg = s3.reg reg :=
    fun reg hRb hB => (hs6Keep reg hRb hB).trans ((hs5Keep reg hRb hB).trans (hs4Keep reg hRb hB))
  have hrefLR : References ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset rbTree6 :=
    references_of_toList fun w hw => by
      rw [htoL6] at hw
      obtain ⟨e, he, hwe⟩ := List.mem_map.mp hw
      exact ⟨e.addr, List.mem_toFinset.mpr (List.mem_map_of_mem he), hwe.symm⟩
  have hdisIdsLR : Disjoint ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset (names rbTree6) := by
    refine hdisIds6.mono_left fun a ha => ?_
    rw [List.mem_toFinset, List.mem_map] at ha ⊢
    obtain ⟨e, he, rfl⟩ := ha
    refine ⟨e, ?_, rfl⟩
    rw [heq]; rcases List.mem_append.mp he with hL | hR
    · exact List.mem_append_left _ (List.mem_append_left _ hL)
    · exact List.mem_append_right _ hR
  have hs6Prev : s6.reg g.rPrevCh = Option.elim prev? .nil (fun e => .ptr e.addr) :=
    (hs6Keep3 g.rPrevCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 12 (by decide)).symm)).trans hs3Prev
  have hs6DllH : s6.reg g.rDllH = s.reg g.rDllH :=
    (hs6Keep3 g.rDllH (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 1 (by decide)).symm)).trans
      (hs3KeepBase g.rDllH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hs6DllT : s6.reg g.rDllT = s.reg g.rDllT :=
    (hs6Keep3 g.rDllT (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 2 (by decide)).symm)).trans
      (hs3KeepBase g.rDllT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hs3Sz : s3.size = s.size := by change s3.heap.keys.card = s.heap.keys.card; rw [hs3HeapRaw, hs2Heap]
  refine ⟨s6, rb6, rbTree6, _, chL, chRet, chR, ptL, ptRet, ptR, headL, tailL, headRet, tailRet, headR, tailR,
    hfull.mono le_rfl (by
      have hs1Sz : s1.size = s.size := rfl
      have hs2Sz : s2.size = s.size := by change s2.heap.keys.card = s.heap.keys.card; rw [hs2Heap]
      omega),
    by nlinarith, by omega, hs6Heap, hdis6P, hdis6F, hrbK6, hst6, hsep6, hen6, hrefLR, hdisIdsLR, hwf6, htoL6,
    hs6Rb, hs6Prev,
    (hs6Keep3 g.rCenterCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 13 (by decide)).symm)).trans hs3Center,
    (hs6Keep3 g.rNextCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 14 (by decide)).symm)).trans hs3Next,
    (hs6Keep3 g.rLeftOut (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 15 (by decide)).symm)).trans hs3LOut,
    (hs6Keep3 g.rRightOut (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 16 (by decide)).symm)).trans hs3ROut,
    (hs6Keep3 g.rLeftTk (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 24 (by decide)).symm)).trans hs3LTk,
    (hs6Keep3 g.rRightTk (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 25 (by decide)).symm)).trans hs3RTk,
    hchAll, hdisL_Ret, hdisL_R, hdisRet_R, hptAll, hdisPtL_Ret, hdisPtL_R, hdisPtRet_R,
    hdllL, hdllRet, hdllR,
    fun hneL => hs6DllH.trans (hdllH_eq hneL), fun hneR => hs6DllT.trans (hdllT_eq hneR),
    hs6Prev.symm ▸ hheadRetEq, ?_⟩
  intro reg h0 h12 h13 h14 h15 h16 h21 h23 h24 h25 h43 _ hB
  exact (hs6Keep3 reg h0 hB).trans
    (hs3KeepBase reg h12 h13 h14 h15 h16 h21 h23 h24 h25 h43 (hB 0) (hB 1))

end PartA

/-! ### 3. Part B: Retire Old Window, Build & Pack Fragment, Reclaim Retired & Temp Rows -/

section PartB

/-- Part B: retire `retiredEs` tickets into `(g.rGoneH, g.rGoneT)`, build the spliced
temporary fragment `fragRows`, hardware-`.release` `chRet ∪ ptRet`, pack `frag` into
fresh `chBorn ∪ ptBorn` at `(g.rNewH, g.rNewT)`, and hardware-`.release` `fragRows`. -/
def retireAndRebuildWindow12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  let prepRetire : Script R 12 :=
    .seq (ops [.assignment (.clear g.rGoneH), .assignment (.clear g.rGoneT),
        .assignment (.copy g.rRightOut g.rStopCh)])
      (.branch (.equal g.rPrevCh g.rNil)
        (ops [.assignment (.copy g.rCenterCh g.rCurCh)])
        (ops [.assignment (.copy g.rPrevCh g.rCurCh)]))
  let prepFrag : Script R 12 := ops [.assignment (.copy g.rSrc (g.reg 26))]
  let prepFree : Script R 12 :=
    .seq (ops [.assignment (.copy g.rRightOut g.rStopCh)])
      (.branch (.equal g.rPrevCh g.rNil)
        (ops [.assignment (.copy g.rCenterCh g.rCurCh)])
        (ops [.assignment (.copy g.rPrevCh g.rCurCh)]))
  let prepPack : Script R 12 := ops [.assignment (.copy g.rFragH g.packRegs.rSrc)]
  .seq g.rT0 (prepRetire.code g.rT0)
    (.seq g.rT0 (retireChunkDLL12 g.rCurCh g.rStopCh g.rGoneH g.rGoneT g.rAr g.rNil
        (g.reg 26) (g.reg 27) (g.reg 28) g.rFlag g.rT0)
      (.seq g.rT0 (prepFrag.code g.rT0)
        (.seq g.rT0 (buildFragment12 g.rPrevCh g.rCenterCh g.rNextCh g.rTgtTk (g.reg 26)
            g.rFragH g.rFragT (g.reg 27) g.rNil (g.reg 28) (g.reg 29) g.rFlag g.rT0)
          (.seq g.rT0 (prepFree.code g.rT0)
            (.seq g.rT0 (freeChunkDLL12 g.rCurCh g.rStopCh (g.reg 26) (g.reg 27) (g.reg 28)
                g.rNil g.rFlag g.rT0)
              (.seq g.rT0 (prepPack.code g.rT0)
                (.seq g.rT0 (packPtList12 g.packRegs)
                  (sweepChain12 g.rFragH (g.reg 26) g.rNil 1))))))))

theorem retireAndRebuildWindow12_runs {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {chRet ptRet callRows tickets otherFrame : Rows 12} {order : List ℕ}
    {leftOut rightOut headRet tailRet : Word}
    {prev? next? : Option ChunkEntry} {eC : ChunkEntry} {p : Point} {exposed : List Point}
    {h : ℕ} (hpos : 0 < h)
    (hheap : s.heap = (chRet ∪ ptRet) ∪ callRows ∪ (tickets ∪ otherFrame))
    (hdisCP : chRet.Disjoint ptRet)
    (hdisRet_C : (chRet ∪ ptRet).Disjoint callRows)
    (hdisRet_TF : (chRet ∪ ptRet).Disjoint (tickets ∪ otherFrame))
    (hdisC_TF : callRows.Disjoint (tickets ∪ otherFrame))
    (hdisT_O : tickets.Disjoint otherFrame)
    (hstop : ∀ a, rightOut = .ptr a → a ∉ chRet.keys)
    (hdllRet : ChunkDLL12 tkAddr tag chRet ptRet leftOut rightOut headRet tailRet
      (prev?.toList ++ [eC] ++ next?.toList))
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hretIn : ∀ e ∈ prev?.toList ++ [eC] ++ next?.toList, ∀ q ∈ e.pts, tag q ∈ lineSet)
    (hexpIn : ∀ q ∈ exposed, tag q ∈ lineSet)
    (hcNd : eC.pts.Nodup) (hpIn : p ∈ eC.pts)
    (hexpList : PointList12 tkAddr tag otherFrame (s.reg g.rSrc) exposed)
    (hprevReg : s.reg g.rPrevCh = Option.elim prev? .nil (fun e => .ptr e.addr))
    (hcenReg : s.reg g.rCenterCh = .ptr eC.addr)
    (hnextReg : s.reg g.rNextCh = Option.elim next? .nil (fun e => .ptr e.addr))
    (hroutReg : s.reg g.rRightOut = rightOut)
    (hheadRet : headRet = (if prev?.isSome then s.reg g.rPrevCh else .ptr eC.addr))
    (htgtReg : s.reg g.rTgtTk = .ptr (tkAddr (tag p)))
    (hHreg : s.reg g.rH = .scalar (h : ℝ)) (hnil : s.reg g.rNil = .nil) :
    let retiredEs := prev?.toList ++ [eC] ++ next?.toList
    let rPts := totalPts (retiredEs.map ChunkEntry.pts)
    let frag := prev?.toList.flatMap ChunkEntry.pts ++
      Merger.splice p exposed eC.pts ++ next?.toList.flatMap ChunkEntry.pts
    ∃ t chBorn ptBorn bornEs callRows1 order1 goneAddrs work,
      (retireAndRebuildWindow12 g).Runs s t work (s.size + rPts + 3 * frag.length + 1) ∧
      work ≤ 70 * rPts + 30 * exposed.length + 126 * frag.length + 258 ∧
      t.heap = (chBorn ∪ ptBorn) ∪ callRows1 ∪ (tickets ∪ otherFrame) ∧
      chBorn.Disjoint ptBorn ∧
      (chBorn ∪ ptBorn).Disjoint callRows1 ∧
      (chBorn ∪ ptBorn).Disjoint (tickets ∪ otherFrame) ∧
      callRows1.Disjoint (tickets ∪ otherFrame) ∧
      bornEs.map ChunkEntry.pts = packList h frag ∧
      ChunkDLL12 tkAddr tag chBorn ptBorn .nil .nil (t.reg g.rNewH) (t.reg g.rNewT) bornEs ∧
      CallPool12 tickets callRows1 (t.reg g.rAr) order1 ∧
      callRows1.keys.card = callRows.keys.card + rPts ∧
      (∀ i row, callRows.lookup i = some row → callRows1.lookup i = some row) ∧
      TkChain12 tkAddr callRows1 goneAddrs (t.reg g.rGoneH) (t.reg g.rGoneT)
        ((retiredEs.map ChunkEntry.pts).flatten.map tag) ∧
      t.reg g.rH = .scalar (h : ℝ) ∧ t.reg g.rNil = .nil ∧
      (∀ reg : Fin R, reg ≠ g.rH → reg ≠ g.rNil → reg ≠ g.rAr → reg ≠ g.rGoneH → reg ≠ g.rGoneT →
        reg ≠ g.rNewH → reg ≠ g.rNewT → reg ≠ g.rFragH → reg ≠ g.rFragT →
        reg ≠ g.rCurCh → reg ≠ g.rStopCh → reg ≠ g.rFlag → reg ≠ g.rT0 →
        (∀ i : Fin 17, reg ≠ g.rbBank i) → t.reg reg = s.reg reg) := by
  intro retiredEs rPts frag
  have hretNe : retiredEs ≠ [] := by simp [retiredEs]
  have hretLen : retiredEs.length ≤ 3 := by cases prev? <;> cases next? <;> simp [retiredEs]
  -- Helper: `startRet` branch evaluates to `headRet`
  have hstartEq : (if s.reg g.rPrevCh = .nil then s.reg g.rCenterCh else s.reg g.rPrevCh) = headRet := by
    rw [hheadRet, hprevReg, hcenReg]; cases prev? <;> simp
  -- Step 1: `prepRetire` + `retireChunkDLL12`
  let prepRetire : Script R 12 :=
    .seq (ops [.assignment (.clear g.rGoneH), .assignment (.clear g.rGoneT),
        .assignment (.copy g.rRightOut g.rStopCh)])
      (.branch (.equal g.rPrevCh g.rNil)
        (ops [.assignment (.copy g.rCenterCh g.rCurCh)])
        (ops [.assignment (.copy g.rPrevCh g.rCurCh)]))
  let s1 := (((s.put g.rGoneH .nil).put g.rGoneT .nil).put g.rStopCh rightOut).put g.rCurCh headRet
  have ev1 : prepRetire.exec s = some s1 := by
    let s1a := ((s.put g.rGoneH .nil).put g.rGoneT .nil).put g.rStopCh rightOut
    have ev1a : (ops [.assignment (.clear g.rGoneH), .assignment (.clear g.rGoneT),
        .assignment (.copy g.rRightOut g.rStopCh)] : Script R 12).exec s = some s1a := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (g.ne (by decide : (16 : Fin 45) ≠ 7)),
        Function.update_of_ne (g.ne (by decide : (16 : Fin 45) ≠ 6)), hroutReg, s1a]
    have hs1aPrev : s1a.reg g.rPrevCh = s.reg g.rPrevCh := by
      simp [s1a, Store.put, Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 22)),
        Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 7)),
        Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 6))]
    have hs1aCen : s1a.reg g.rCenterCh = s.reg g.rCenterCh := by
      simp [s1a, Store.put, Function.update_of_ne (g.ne (by decide : (13 : Fin 45) ≠ 22)),
        Function.update_of_ne (g.ne (by decide : (13 : Fin 45) ≠ 7)),
        Function.update_of_ne (g.ne (by decide : (13 : Fin 45) ≠ 6))]
    have hs1aNil : s1a.reg g.rNil = .nil := by
      simp [s1a, Store.put, Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 22)),
        Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 7)),
        Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 6)), hnil]
    dsimp only [prepRetire]; rw [Script.exec, ev1a, Option.bind_some]
    by_cases hpn : s.reg g.rPrevCh = .nil
    · have hbr : (Comparison.equal g.rPrevCh g.rNil).target s1a = some true := by
        simp [Comparison.target, hs1aPrev, hs1aNil, hpn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hs1aCen, Option.bind_some]
      simp [← hstartEq, hpn, s1, s1a]
    · have hbr : (Comparison.equal g.rPrevCh g.rNil).target s1a = some false := by
        simp [Comparison.target, hs1aPrev, hs1aNil, hpn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hs1aPrev, Option.bind_some]
      simp [← hstartEq, hpn, s1, s1a]
  have step1 := (prepRetire.sound g.rT0 ev1).1
  have hcost1 : prepRetire.cost ≤ 10 := by simp [prepRetire, ops, Script.cost]
  have hs1Keep : ∀ reg : Fin R, reg ≠ g.rGoneH → reg ≠ g.rGoneT → reg ≠ g.rStopCh → reg ≠ g.rCurCh →
      s1.reg reg = s.reg reg := fun reg h6 h7 h22 h21 => by
    simp [s1, Store.put, Function.update_of_ne h21, Function.update_of_ne h22,
      Function.update_of_ne h7, Function.update_of_ne h6]
  have hdisC_All : callRows.Disjoint ((chRet ∪ ptRet) ∪ (tickets ∪ otherFrame)) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisRet_C, hdisC_TF⟩
  have hs1HeapC : s1.heap = callRows ∪ ((chRet ∪ ptRet) ∪ (tickets ∪ otherFrame)) := by
    change s.heap = _; rw [hheap,
      rows_union_comm hdisRet_C, rows_union_assoc]
  have hdistRetire : [g.rCurCh, g.rStopCh, g.rGoneH, g.rGoneT, g.rAr, g.rNil, g.reg 26, g.reg 27, g.reg 28, g.rFlag, g.rT0].Nodup := by
    let idx : List (Fin 45) := [21, 22, 6, 7, 5, 4, 26, 27, 28, 43, 44]
    have hnd : idx.Nodup := by decide
    simpa [idx] using hnd.map g.inj
  have hsliceRet : ChunkSlice12 tkAddr tag ((chRet ∪ ptRet) ∪ (tickets ∪ otherFrame)) rightOut
      (s1.reg g.rCurCh) (retiredEs.map ChunkEntry.pts) := by
    have h1 := hdllRet.slice (frame := tickets ∪ otherFrame) hdisCP hstop
    rw [ite_eq_right hretNe] at h1
    simpa [retiredEs, s1, Store.put] using h1
  have hs1GoneH : s1.reg g.rGoneH = .nil := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (6 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (6 : Fin 45) ≠ 22)),
      Function.update_of_ne (g.ne (by decide : (6 : Fin 45) ≠ 7))]
  have hs1GoneT : s1.reg g.rGoneT = .nil := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (7 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (7 : Fin 45) ≠ 22))]
  have hs1Stop : s1.reg g.rStopCh = rightOut := by
    simp [s1, Store.put, Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 21))]
  have hs1Nil : s1.reg g.rNil = .nil := (hs1Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil
  have hs1Ar : s1.reg g.rAr = s.reg g.rAr := hs1Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  obtain ⟨s2, callRows1, order1, goneAddrs, wRet, step2, hwRet, hs2HeapC, hdisC1_All, hpool1,
      hcardC1, hpresC1, _, hchain1, hs2Keep⟩ :=
    retireChunkDLL12_runs hdistRetire s1 callRows.keys hs1HeapC hdisC_All htkPts (hs1Ar.symm ▸ hpool)
      Finset.Subset.rfl (fun _ h => by cases h) hs1Stop hs1Nil hsliceRet
      (fun c hc q hq => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact hretIn e he q hq)
      (show TkChain12 tkAddr callRows [] (s1.reg g.rGoneH) (s1.reg g.rGoneT) [] from ⟨hs1GoneH, hs1GoneT⟩)
  have hpresC1' : ∀ i row, callRows.lookup i = some row → callRows1.lookup i = some row := fun i row rd =>
    (hpresC1 i (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))).trans rd
  have hs2Sz : s2.size = s.size + rPts := by
    unfold PointerMachine.Store.size
    rw [hs2HeapC, rows_union_card hdisC1_All, hcardC1, show s.heap = _ from hs1HeapC, rows_union_card hdisC_All]
    change callRows.keys.card + rPts + _ = callRows.keys.card + _ + rPts; omega
  have hs2KeepOut : ∀ reg : Fin R, reg ≠ g.rGoneH → reg ≠ g.rGoneT → reg ≠ g.rAr → reg ≠ g.rCurCh →
      reg ≠ g.rStopCh → reg ≠ g.reg 26 → reg ≠ g.reg 27 → reg ≠ g.reg 28 → reg ≠ g.rFlag → reg ≠ g.rT0 →
      s2.reg reg = s.reg reg := fun reg h6 h7 h5 h21 h22 h26 h27 h28 h43 h44 =>
    (hs2Keep reg h21 h6 h7 h5 h26 h27 h28 h43 h44).trans (hs1Keep reg h6 h7 h22 h21)
  -- Step 2: `prepFrag` + `buildFragment12`
  let s3 := s2.put (g.reg 26) (s2.reg g.rSrc)
  have ev3 : (ops [.assignment (.copy g.rSrc (g.reg 26))] : Script R 12).exec s2 = some s3 := rfl
  have step3 := ((ops [.assignment (.copy g.rSrc (g.reg 26))] : Script R 12).sound g.rT0 ev3).1
  have hcost3 : (ops [.assignment (.copy g.rSrc (g.reg 26))] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  have hs3Keep2 : ∀ reg : Fin R, reg ≠ g.reg 26 → s3.reg reg = s2.reg reg := fun reg h => Function.update_of_ne h ..
  have hdistFrag : [g.rPrevCh, g.rCenterCh, g.rNextCh, g.rTgtTk, g.reg 26, g.rFragH, g.rFragT,
      g.reg 27, g.rNil, g.reg 28, g.reg 29, g.rFlag, g.rT0].Nodup := by
    let idx : List (Fin 45) := [12, 13, 14, 11, 26, 19, 20, 27, 4, 28, 29, 43, 44]
    have hnd : idx.Nodup := by decide
    simpa [idx] using hnd.map g.inj
  have liftRetToS3 : ∀ i r, (chRet ∪ ptRet).lookup i = some r → s3.heap.lookup i = some r := fun i r rd => by
    have hm : i ∈ chRet ∪ ptRet := Finmap.mem_of_lookup_eq_some rd
    have hnC1 : i ∉ callRows1 := fun m => hdisC1_All i m (Finmap.mem_union.mpr (.inl hm))
    change s2.heap.lookup i = some r
    rw [hs2HeapC, Finmap.lookup_union_right hnC1, Finmap.lookup_union_left hm, rd]
  have liftOtherToS3 : ∀ i r, otherFrame.lookup i = some r → s3.heap.lookup i = some r := fun i r rd => by
    have hm : i ∈ otherFrame := Finmap.mem_of_lookup_eq_some rd
    have hnC1 : i ∉ callRows1 := fun m => hdisC1_All i m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hm))))
    have hnRet : i ∉ chRet ∪ ptRet := fun m => hdisRet_TF i m (Finmap.mem_union.mpr (.inr hm))
    have hnT : i ∉ tickets := fun m => hdisT_O i m hm
    change s2.heap.lookup i = some r
    rw [hs2HeapC, Finmap.lookup_union_right hnC1, Finmap.lookup_union_right hnRet, Finmap.lookup_union_right hnT, rd]
  have hs3Prev : s3.reg g.rPrevCh = Option.elim prev? .nil (fun e => .ptr e.addr) :=
    (hs3Keep2 g.rPrevCh (g.ne (by decide))).trans
      ((hs2KeepOut g.rPrevCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hprevReg)
  have hs3Cen : s3.reg g.rCenterCh = .ptr eC.addr :=
    (hs3Keep2 g.rCenterCh (g.ne (by decide))).trans
      ((hs2KeepOut g.rCenterCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hcenReg)
  have hs3Next : s3.reg g.rNextCh = Option.elim next? .nil (fun e => .ptr e.addr) :=
    (hs3Keep2 g.rNextCh (g.ne (by decide))).trans
      ((hs2KeepOut g.rNextCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnextReg)
  have hs3Tgt : s3.reg g.rTgtTk = .ptr (tkAddr (tag p)) :=
    (hs3Keep2 g.rTgtTk (g.ne (by decide))).trans
      ((hs2KeepOut g.rTgtTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans htgtReg)
  have hs3Nil : s3.reg g.rNil = .nil :=
    (hs3Keep2 g.rNil (g.ne (by decide))).trans
      ((hs2KeepOut g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil)
  have hs3Exp : s3.reg (g.reg 26) = s.reg g.rSrc :=
    (Function.update_self ..).trans
      (hs2KeepOut g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hprevArg : match prev? with
      | none => s3.reg g.rPrevCh = .nil
      | some a => s3.reg g.rPrevCh = .ptr a.addr ∧
          ∃ row ptH, s3.heap.lookup a.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag s3.heap ptH a.pts := by
    cases hP : prev? with
    | none => simpa [hP] using hs3Prev
    | some a =>
      have haIn : a ∈ retiredEs := by simp [retiredEs, hP]
      obtain ⟨row, ptH, rd, r1, hpl⟩ := chunkDLL_mem_ptList hdllRet hdisCP haIn
      exact ⟨by simpa [hP] using hs3Prev, row, ptH, liftRetToS3 _ _ rd, r1, hpl.mono liftRetToS3⟩
  have hcenArg : s3.reg g.rCenterCh = .ptr eC.addr ∧
      ∃ row ptH, s3.heap.lookup eC.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag s3.heap ptH eC.pts := by
    have hcIn : eC ∈ retiredEs := by simp [retiredEs]
    obtain ⟨row, ptH, rd, r1, hpl⟩ := chunkDLL_mem_ptList hdllRet hdisCP hcIn
    exact ⟨hs3Cen, row, ptH, liftRetToS3 _ _ rd, r1, hpl.mono liftRetToS3⟩
  have hnextArg : match next? with
      | none => s3.reg g.rNextCh = .nil
      | some b => s3.reg g.rNextCh = .ptr b.addr ∧
          ∃ row ptH, s3.heap.lookup b.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag s3.heap ptH b.pts := by
    cases hN : next? with
    | none => simpa [hN] using hs3Next
    | some b =>
      have hbIn : b ∈ retiredEs := by simp [retiredEs, hN]
      obtain ⟨row, ptH, rd, r1, hpl⟩ := chunkDLL_mem_ptList hdllRet hdisCP hbIn
      exact ⟨by simpa [hN] using hs3Next, row, ptH, liftRetToS3 _ _ rd, r1, hpl.mono liftRetToS3⟩
  have hinjC : ∀ x ∈ eC.pts, x = p ↔ tkAddr (tag x) = tkAddr (tag p) := fun x hx =>
    ⟨fun eq => by rw [eq], fun eq =>
      pointAt12_point_inj (htkPts x (hretIn eC (by simp) x hx))
        (htkPts p (hretIn eC (by simp) p hpIn)) eq⟩
  obtain ⟨s4, fragRows, fragAddrs, wFrag, step4, hwFrag, hs4HeapRaw, hdisFrag_S3, hfragPt, hs4Keep⟩ :=
    buildFragment12_runs hdistFrag s3 (prev? := prev?) (next? := next?) (center := eC) (exposed := exposed) (target := p)
      rfl hprevArg hcenArg hnextArg hcNd hinjC
      (fun _ => hs3Exp ▸ hexpList.mono liftOtherToS3) hs3Tgt hs3Nil
  have hs4Sz : s4.size = s2.size + frag.length := by
    unfold PointerMachine.Store.size
    rw [hs4HeapRaw, rows_union_card hdisFrag_S3, hfragPt.card_eq, Nat.add_comm]; rfl
  -- Step 3: `prepFree` + `freeChunkDLL12` (frees `chRet ∪ ptRet`!)
  let prepFree : Script R 12 :=
    .seq (ops [.assignment (.copy g.rRightOut g.rStopCh)])
      (.branch (.equal g.rPrevCh g.rNil)
        (ops [.assignment (.copy g.rCenterCh g.rCurCh)])
        (ops [.assignment (.copy g.rPrevCh g.rCurCh)]))
  have hs4Prev : s4.reg g.rPrevCh = s.reg g.rPrevCh :=
    (hs4Keep g.rPrevCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans (hs3Prev.trans hprevReg.symm)
  have hs4Cen : s4.reg g.rCenterCh = s.reg g.rCenterCh :=
    (hs4Keep g.rCenterCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans (hs3Cen.trans hcenReg.symm)
  have hs4ROut : s4.reg g.rRightOut = rightOut :=
    (hs4Keep g.rRightOut (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep2 g.rRightOut (g.ne (by decide))).trans
        ((hs2KeepOut g.rRightOut (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hroutReg))
  have hs4Nil : s4.reg g.rNil = .nil :=
    (hs4Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs3Nil
  let s5 := (s4.put g.rStopCh rightOut).put g.rCurCh headRet
  have ev5 : prepFree.exec s4 = some s5 := by
    let s5a := s4.put g.rStopCh rightOut
    have ev5a : (ops [.assignment (.copy g.rRightOut g.rStopCh)] : Script R 12).exec s4 = some s5a := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4ROut, s5a]
    have hs5aPrev : s5a.reg g.rPrevCh = s.reg g.rPrevCh := (Function.update_of_ne (g.ne (by decide : (12 : Fin 45) ≠ 22)) ..).trans hs4Prev
    have hs5aCen : s5a.reg g.rCenterCh = s.reg g.rCenterCh := (Function.update_of_ne (g.ne (by decide : (13 : Fin 45) ≠ 22)) ..).trans hs4Cen
    have hs5aNil : s5a.reg g.rNil = .nil := (Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 22)) ..).trans hs4Nil
    dsimp only [prepFree]; rw [Script.exec, ev5a, Option.bind_some]
    by_cases hpn : s.reg g.rPrevCh = .nil
    · have hbr : (Comparison.equal g.rPrevCh g.rNil).target s5a = some true := by simp [Comparison.target, hs5aPrev, hs5aNil, hpn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hs5aCen, Option.bind_some]
      simp [← hstartEq, hpn, s5, s5a]
    · have hbr : (Comparison.equal g.rPrevCh g.rNil).target s5a = some false := by simp [Comparison.target, hs5aPrev, hs5aNil, hpn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hs5aPrev, Option.bind_some]
      simp [← hstartEq, hpn, s5, s5a]
  have step5 := (prepFree.sound g.rT0 ev5).1
  have hcost5 : prepFree.cost ≤ 6 := by simp [prepFree, ops, Script.cost]
  have hdisC1_Ret : callRows1.Disjoint (chRet ∪ ptRet) := fun i h1 h2 => hdisC1_All i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisC1_TF : callRows1.Disjoint (tickets ∪ otherFrame) := fun i h1 h2 => hdisC1_All i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisFrag_C1 : fragRows.Disjoint callRows1 := fun i h1 h2 => hdisFrag_S3 i h1 (by change i ∈ s2.heap; rw [hs2HeapC]; exact Finmap.mem_union.mpr (.inl h2))
  have hdisFrag_Ret : fragRows.Disjoint (chRet ∪ ptRet) := fun i h1 h2 => hdisFrag_S3 i h1 (by change i ∈ s2.heap; rw [hs2HeapC]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))
  have hdisFrag_TF : fragRows.Disjoint (tickets ∪ otherFrame) := fun i h1 h2 => hdisFrag_S3 i h1 (by change i ∈ s2.heap; rw [hs2HeapC]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisRet_Rest5 : (chRet ∪ ptRet).Disjoint (fragRows ∪ (callRows1 ∪ (tickets ∪ otherFrame))) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisFrag_Ret, rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisC1_Ret, hdisRet_TF⟩⟩
  have hs5HeapFree : s5.heap = (chRet ∪ ptRet) ∪ (fragRows ∪ (callRows1 ∪ (tickets ∪ otherFrame))) := by
    change s4.heap = _; rw [hs4HeapRaw]; change fragRows ∪ s2.heap = _; rw [hs2HeapC]
    apply Finmap.ext_lookup; intro i
    by_cases hr : i ∈ chRet ∪ ptRet
    · have hnf : i ∉ fragRows := fun m => hdisFrag_Ret i m hr
      have hnc : i ∉ callRows1 := fun m => hdisC1_Ret i m hr
      rw [Finmap.lookup_union_right hnf, Finmap.lookup_union_right hnc, Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
    · rw [Finmap.lookup_union_right hr]
      by_cases hf : i ∈ fragRows
      · rw [Finmap.lookup_union_left hf, Finmap.lookup_union_left hf]
      · rw [Finmap.lookup_union_right hf, Finmap.lookup_union_right hf]
        by_cases hc : i ∈ callRows1
        · rw [Finmap.lookup_union_left hc, Finmap.lookup_union_left hc]
        · rw [Finmap.lookup_union_right hc, Finmap.lookup_union_right hc, Finmap.lookup_union_right hr]
  have hdistFree : [g.rCurCh, g.rStopCh, g.reg 26, g.reg 27, g.reg 28, g.rNil, g.rFlag, g.rT0].Nodup := by
    let idx : List (Fin 45) := [21, 22, 26, 27, 28, 4, 43, 44]
    have hnd : idx.Nodup := by decide
    simpa [idx] using hnd.map g.inj
  have hs5Cur : s5.reg g.rCurCh = (if retiredEs = [] then rightOut else headRet) := by
    rw [ite_eq_right hretNe]; exact Function.update_self ..
  have hs5Stop : s5.reg g.rStopCh = rightOut := by
    simp [s5, Store.put, Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 21))]
  have hs5Nil : s5.reg g.rNil = .nil := by
    simp [s5, Store.put, Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 22)), hs4Nil]
  obtain ⟨s6, wFree, step6, hwFree, hs6HeapRaw, hs6Keep⟩ :=
    freeChunkDLL12_runs hdistFree s5 hs5HeapFree hdisCP hdisRet_Rest5 hstop hdllRet hs5Cur hs5Stop hs5Nil
  have hs6Sz : s6.size = s.size + frag.length - retiredEs.length := by
    have h1 := hdllRet.ch_card
    have h2 := hdllRet.keys_eq.2.2
    have hdisFr_C1TF : fragRows.Disjoint (callRows1 ∪ (tickets ∪ otherFrame)) :=
      rows_disjoint_union_right.mpr ⟨hdisFrag_C1, hdisFrag_TF⟩
    have hszRet : (chRet ∪ ptRet).keys.card = retiredEs.length + rPts := by
      rw [rows_union_card hdisCP, h1, h2]
    unfold PointerMachine.Store.size
    rw [hs6HeapRaw, rows_union_card hdisFr_C1TF, hfragPt.card_eq, rows_union_card hdisC1_TF, hcardC1,
      hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisRet_TF, hdisC_TF⟩),
      rows_union_card hdisRet_C, hszRet]
    dsimp only [frag, rPts, retiredEs]
    omega
  -- Step 4: `prepPack` + `packPtList12 g.packRegs`
  let s7 := s6.put g.packRegs.rSrc (s6.reg g.rFragH)
  have ev7 : (ops [.assignment (.copy g.rFragH g.packRegs.rSrc)] : Script R 12).exec s6 = some s7 := rfl
  have step7 := ((ops [.assignment (.copy g.rFragH g.packRegs.rSrc)] : Script R 12).sound g.rT0 ev7).1
  have hcost7 : (ops [.assignment (.copy g.rFragH g.packRegs.rSrc)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  have hs6FragH : s6.reg g.rFragH = s4.reg g.rFragH :=
    (hs6Keep g.rFragH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      (by simp [s5, Store.put, Function.update_of_ne (g.ne (by decide : (19 : Fin 45) ≠ 21)),
        Function.update_of_ne (g.ne (by decide : (19 : Fin 45) ≠ 22))])
  have hs6H : s6.reg g.rH = .scalar (h : ℝ) :=
    (hs6Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
        ((hs4Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
          ((hs3Keep2 g.rH (g.ne (by decide))).trans
            ((hs2KeepOut g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
              (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hHreg)))))
  have hs6Nil : s6.reg g.rNil = .nil :=
    (hs6Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs5Nil
  have hs7Src : PointList12 tkAddr tag s7.heap (s7.reg g.packRegs.rSrc) frag := by
    rw [show s7.reg g.packRegs.rSrc = s4.reg g.rFragH from (Function.update_self ..).trans hs6FragH]
    change PointList12 tkAddr tag s6.heap _ _
    rw [hs6HeapRaw]
    exact hfragPt.pointList12_self.mono fun i r rd => by
      rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  have hfragIn : ∀ q ∈ frag, tag q ∈ lineSet := fun q hq => by
    simp only [frag, List.mem_append, List.mem_flatMap, Option.mem_toList] at hq
    rcases hq with (⟨a, ha, hqa⟩ | hsp) | ⟨b, hb, hqb⟩
    · exact hretIn a (by simp [ha]) q hqa
    · have hmemSp : q ∈ exposed ∨ q ∈ eC.pts := by
        clear * - hsp; generalize eC.pts = xs at hsp ⊢; induction xs with
        | nil => simp [Merger.splice] at hsp
        | cons x xs ih =>
          by_cases hx : x = p
          · simp only [Merger.splice, hx, ite_true, List.mem_append] at hsp
            rcases hsp with h1 | h2
            · exact .inl h1
            · exact .inr (.tail _ h2)
          · simp only [Merger.splice, hx, ite_false, List.mem_cons] at hsp
            rcases hsp with rfl | h2
            · exact .inr (.head _)
            · rcases ih h2 with h3 | h4
              · exact .inl h3
              · exact .inr (.tail _ h4)
      exact hmemSp.elim (hexpIn q) (hretIn eC (by simp) q)
    · exact hretIn b (by simp [hb]) q hqb
  have htkFrag : ∀ q ∈ frag, PointAt12 s7.heap (tkAddr (tag q)) (Row.ofPoint tag q) := fun q hq => by
    obtain ⟨tkR, rdT, hrest⟩ := htkPts q (hfragIn q hq)
    have hmT : tkAddr (tag q) ∈ tickets := Finmap.mem_of_lookup_eq_some rdT
    have hnFr : tkAddr (tag q) ∉ fragRows := fun m => hdisFrag_TF _ m (Finmap.mem_union.mpr (.inl hmT))
    have hnC1 : tkAddr (tag q) ∉ callRows1 := fun m => hdisC1_TF _ m (Finmap.mem_union.mpr (.inl hmT))
    refine ⟨tkR, ?_, hrest⟩
    change s6.heap.lookup _ = some tkR
    rw [hs6HeapRaw, Finmap.lookup_union_right hnFr, Finmap.lookup_union_right hnC1, Finmap.lookup_union_left hmT, rdT]
  have hs7H : s7.reg g.packRegs.rH = .scalar (h : ℝ) := by
    change Function.update s6.reg (g.reg 26) (s6.reg g.rFragH) (g.reg 3) = _
    rw [Function.update_of_ne (g.ne (by decide : (3 : Fin 45) ≠ 26))]; exact hs6H
  have hs7Nil : s7.reg g.packRegs.rNil = .nil := by
    change Function.update s6.reg (g.reg 26) (s6.reg g.rFragH) (g.reg 4) = _
    rw [Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 26))]; exact hs6Nil
  obtain ⟨s8, chBorn, ptBorn, bornEs, wPack, step8, hwPack, hs8HeapRaw, hdisBornCP, hdisBorn_S7,
      hbornEq, hdllBorn, hs8H, hs8Nil, hs8Keep⟩ :=
    packPtList12_runs g.packRegs s7 hpos rfl hs7Src htkFrag hs7H hs7Nil
  -- Step 5: `sweepChain12 g.rFragH (g.reg 26) g.rNil 1` (frees 100% of `fragRows`!)
  have hdisFr_Born : fragRows.Disjoint (chBorn ∪ ptBorn) := fun i h1 h2 =>
    hdisBorn_S7 i h2 (by change i ∈ s6.heap; rw [hs6HeapRaw]; exact Finmap.mem_union.mpr (.inl h1))
  have hdisBorn_C1 : (chBorn ∪ ptBorn).Disjoint callRows1 := fun i h1 h2 =>
    hdisBorn_S7 i h1 (by change i ∈ s6.heap; rw [hs6HeapRaw]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))
  have hdisBorn_TF : (chBorn ∪ ptBorn).Disjoint (tickets ∪ otherFrame) := fun i h1 h2 =>
    hdisBorn_S7 i h1 (by change i ∈ s6.heap; rw [hs6HeapRaw]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisFr_Out : fragRows.Disjoint ((chBorn ∪ ptBorn) ∪ callRows1 ∪ (tickets ∪ otherFrame)) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisFr_Born, hdisFrag_C1⟩, hdisFrag_TF⟩
  have hs8HeapSweep : s8.heap = fragRows ∪ ((chBorn ∪ ptBorn) ∪ callRows1 ∪ (tickets ∪ otherFrame)) := by
    rw [hs8HeapRaw]; change chBorn ∪ ptBorn ∪ s6.heap = _; rw [hs6HeapRaw]
    apply Finmap.ext_lookup; intro i
    by_cases hf : i ∈ fragRows
    · have hnB : i ∉ chBorn ∪ ptBorn := fun m => hdisFr_Born i hf m
      rw [Finmap.lookup_union_right hnB, Finmap.lookup_union_left hf, Finmap.lookup_union_left hf]
    · rw [Finmap.lookup_union_right hf]
      by_cases hb : i ∈ chBorn ∪ ptBorn
      · rw [Finmap.lookup_union_left hb, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hb)), Finmap.lookup_union_left hb]
      · rw [Finmap.lookup_union_right hb, Finmap.lookup_union_right hf]
        by_cases hc : i ∈ callRows1
        · rw [Finmap.lookup_union_left hc, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hb]
        · rw [Finmap.lookup_union_right hc, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hb hc)]
  have hs8FragH : s8.reg g.rFragH = s4.reg g.rFragH :=
    (hs8Keep g.rFragH (fun i => by fin_cases i <;> exact g.ne (by decide))).trans
      ((Function.update_of_ne (g.ne (by decide : (19 : Fin 45) ≠ 26)) ..).trans hs6FragH)
  obtain ⟨hfrK, hfrNd, hfrLen⟩ := hfragPt.keys_eq
  obtain ⟨hspFr, hfrontFr⟩ := hfragPt.arenaSpine
  have hspS8 : Arena.SpineAt 1 s8.heap fragAddrs := hs8HeapSweep ▸ spineAt_union_left hspFr
  obtain ⟨s9, step9, hs9HeapRaw, _, _, hs9Keep⟩ :=
    sweepChain12_runs (g.ne (by decide : (19 : Fin 45) ≠ 26)) (g.ne (by decide : (19 : Fin 45) ≠ 4))
      (g.ne (by decide : (26 : Fin 45) ≠ 4)) 1 s8 fragAddrs hfrNd hspS8 (hs8FragH.trans hfrontFr) hs8Nil
  have hs9Heap : s9.heap = (chBorn ∪ ptBorn) ∪ callRows1 ∪ (tickets ∪ otherFrame) := by
    rw [hs9HeapRaw, hs8HeapSweep]
    exact clearedRows_union_disjoint hdisFr_Out hfrK.symm
  have hfull : (retireAndRebuildWindow12 g).Runs s s9 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2 (Routine.seq_runs g.rT0 step3
      (Routine.seq_runs g.rT0 step4 (Routine.seq_runs g.rT0 step5 (Routine.seq_runs g.rT0 step6
        (Routine.seq_runs g.rT0 step7 (Routine.seq_runs g.rT0 step8 step9)))))))
  have hrPtsParts : (prev?.toList.flatMap ChunkEntry.pts).length + eC.pts.length +
      (next?.toList.flatMap ChunkEntry.pts).length = rPts := by
    dsimp only [rPts, retiredEs]
    cases prev? <;> cases next? <;> simp [totalPts]; omega
  have hs8SzLe : s8.size ≤ s6.size + 2 * frag.length + 1 := step8.output_size
  have hs9NewH : s9.reg g.rNewH = s8.reg g.packRegs.rDoneH := hs9Keep g.rNewH (g.ne (by decide)) (g.ne (by decide))
  have hs9NewT : s9.reg g.rNewT = s8.reg g.packRegs.rDoneT := hs9Keep g.rNewT (g.ne (by decide)) (g.ne (by decide))
  have hs9Ar : s9.reg g.rAr = s2.reg g.rAr :=
    (hs9Keep g.rAr (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs8Keep g.rAr (fun i => by fin_cases i <;> exact g.ne (by decide))).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans
          ((hs6Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
              ((hs4Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
                (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
                (hs3Keep2 g.rAr (g.ne (by decide)))))))))
  have hs9GoneH : s9.reg g.rGoneH = s2.reg g.rGoneH :=
    (hs9Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs8Keep g.rGoneH (fun i => by fin_cases i <;> exact g.ne (by decide))).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans
          ((hs6Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
              ((hs4Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
                (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
                (hs3Keep2 g.rGoneH (g.ne (by decide)))))))))
  have hs9GoneT : s9.reg g.rGoneT = s2.reg g.rGoneT :=
    (hs9Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs8Keep g.rGoneT (fun i => by fin_cases i <;> exact g.ne (by decide))).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans
          ((hs6Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
              ((hs4Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
                (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
                (hs3Keep2 g.rGoneT (g.ne (by decide)))))))))
  refine ⟨s9, chBorn, ptBorn, bornEs, callRows1, order1, goneAddrs, _,
    hfull.mono le_rfl (by
      have hs1Sz : s1.size = s.size := rfl
      have hs3Sz : s3.size = s2.size := rfl
      have hs5Sz : s5.size = s4.size := rfl
      have hs7Sz : s7.size = s6.size := rfl
      simp only [max_le_iff]
      dsimp only [frag, rPts, retiredEs] at *
      omega),
    by
      have hlenMap : (retiredEs.map ChunkEntry.pts).length = retiredEs.length := List.length_map ..
      have hretPts := ChunkDLL12.len_le_totalPts retiredEs
      rw [hlenMap] at hwRet
      dsimp only [frag, rPts, retiredEs] at *
      simp only [List.length_map] at *
      omega,
    hs9Heap, hdisBornCP, hdisBorn_C1, hdisBorn_TF, hdisC1_TF, hbornEq,
    hs9NewH.symm ▸ hs9NewT.symm ▸ hdllBorn, hs9Ar.symm ▸ hpool1, hcardC1, hpresC1',
    by rw [hs9GoneH, hs9GoneT]; exact hchain1,
    (hs9Keep g.rH (g.ne (by decide)) (g.ne (by decide))).trans hs8H,
    (hs9Keep g.rNil (g.ne (by decide)) (g.ne (by decide))).trans hs8Nil, ?_⟩
  intro reg h3 h4 h5 h6 h7 h17 h18 h19 h20 h21 h22 h43 h44 hB
  rw [hs9Keep reg h19 (hB 0)]
  have hnotPack : ∀ i : Fin 18, reg ≠ g.packRegs.reg i := fun i => by
    fin_cases i
    · exact hB 0
    · exact h3
    · exact hB 1
    · exact h17
    · exact h18
    · exact hB 2
    · exact hB 3
    · exact hB 4
    · exact h4
    · exact hB 5
    · exact hB 6
    · exact hB 7
    · exact hB 8
    · exact hB 9
    · exact hB 10
    · exact hB 11
    · exact h43
    · exact h44
  rw [hs8Keep reg hnotPack]
  dsimp only [s7, Store.put]
  rw [Function.update_of_ne (show reg ≠ g.packRegs.rSrc from hB 0)]
  rw [hs6Keep reg h21 (hB 0) (hB 1) (hB 2) h43]
  dsimp only [s5, Store.put]
  rw [Function.update_of_ne h21, Function.update_of_ne h22]
  rw [hs4Keep reg (hB 0) h19 h20 (hB 1) (hB 2) (hB 3) h43 h44, hs3Keep2 reg (hB 0)]
  exact hs2KeepOut reg h6 h7 h5 h21 h22 (hB 0) (hB 1) (hB 2) h43 h44

end PartB

/-! ### 4. Part C: In-Place DLL Splicer (`spliceWindowSc`), RB Insertion & Description (`spliceInsertDescribe12`) -/

section PartC

/-- Set `rNewH[4] := rLeftOut` and `rNewT[5] := rRightOut` when `rNewH ≠ nil`. -/
def linkBornEndsSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .branch (.equal g.rNewH g.rNil) (ops [])
    (ops [.write g.rNewH 4 g.rLeftOut, .write g.rNewT 5 g.rRightOut])

/-- Link `rLeftOut` (or `rDllH` if `rLeftOut = nil`) forward to `if rNewH = nil then rRightOut else rNewH`. -/
def linkLeftOuterSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .seq (.branch (.equal g.rNewH g.rNil)
      (ops [.assignment (.copy g.rRightOut g.rCurCh)])
      (ops [.assignment (.copy g.rNewH g.rCurCh)]))
    (.branch (.equal g.rLeftOut g.rNil)
      (ops [.assignment (.copy g.rCurCh g.rDllH)])
      (ops [.write g.rLeftOut 5 g.rCurCh]))

/-- Link `rRightOut` (or `rDllT` if `rRightOut = nil`) backward to `if rNewH = nil then rLeftOut else rNewT`. -/
def linkRightOuterSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .seq (.branch (.equal g.rNewH g.rNil)
      (ops [.assignment (.copy g.rLeftOut g.rCurCh)])
      (ops [.assignment (.copy g.rNewT g.rCurCh)]))
    (.branch (.equal g.rRightOut g.rNil)
      (ops [.assignment (.copy g.rCurCh g.rDllT)])
      (ops [.write g.rRightOut 4 g.rCurCh]))

/-- Splice `bornEs` in `(rNewH, rNewT)` between `rLeftOut` and `rRightOut`, updating `(rDllH, rDllT)`. -/
def spliceWindowSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .seq (linkBornEndsSc g) (.seq (linkLeftOuterSc g) (linkRightOuterSc g))

theorem spliceWindowSc_cost {R : ℕ} (g : ChunkRegs R) : (spliceWindowSc g).cost ≤ 30 := by
  simp [spliceWindowSc, linkBornEndsSc, linkLeftOuterSc, linkRightOuterSc, ops, Script.cost]

private theorem rows_keys_insert_mem {F : ℕ} {m : Rows F} {a : ℕ} {row : Fin F → Word}
    (ha : a ∈ m) : (m.insert a row).keys = m.keys := by
  ext i; simp only [Finmap.mem_keys, Finmap.mem_insert]; exact ⟨fun h => h.elim (· ▸ ha) id, .inr⟩

private theorem linkBornEndsSc_exec {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chBorn ptBorn frame : Rows 12} {bornEs : List ChunkEntry}
    (hheap : s.heap = chBorn ∪ frame) (hdis : chBorn.Disjoint frame)
    (hdllBorn : ChunkDLL12 tkAddr tag chBorn ptBorn .nil .nil (s.reg g.rNewH) (s.reg g.rNewT) bornEs)
    (hnil : s.reg g.rNil = .nil) :
    ∃ s1 chBorn', (linkBornEndsSc g).exec s = some s1 ∧
      s1.reg = s.reg ∧
      s1.heap = chBorn' ∪ frame ∧
      chBorn'.keys = chBorn.keys ∧
      chBorn'.Disjoint frame ∧
      ChunkDLL12 tkAddr tag chBorn' ptBorn (s.reg g.rLeftOut) (s.reg g.rRightOut) (s.reg g.rNewH) (s.reg g.rNewT) bornEs := by
  cases bornEs with
  | nil =>
    obtain ⟨rfl, rfl, hNH, hNT⟩ := hdllBorn
    have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some true := by
      simp [Comparison.target, hNH, hnil]
    refine ⟨s, ∅, ?_, rfl, hheap, rfl, hdis, ⟨rfl, rfl, hNH, hNT⟩⟩
    simp [linkBornEndsSc, Script.exec, hcmp, ops]
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    obtain ⟨hPtr, hRow, hNH, rdH, hdll1⟩ := hdllBorn.set_left hne (s.reg g.rLeftOut)
    obtain ⟨tPtr, tRow, hNT, rdT, hdll2⟩ := hdll1.set_right hne (s.reg g.rRightOut)
    have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some false := by
      simp [Comparison.target, hNH, hnil]
    have hmH : hPtr ∈ chBorn := Finmap.mem_of_lookup_eq_some rdH
    have hnFH : hPtr ∉ frame := fun m => hdis hPtr hmH m
    let ch1 := chBorn.insert hPtr (Function.update hRow 4 (s.reg g.rLeftOut))
    have hk1 : ch1.keys = chBorn.keys := rows_keys_insert_mem hmH
    have hmT1 : tPtr ∈ ch1 := Finmap.mem_of_lookup_eq_some rdT
    have hmT : tPtr ∈ chBorn := Finmap.mem_keys.mp (hk1 ▸ Finmap.mem_keys.mpr hmT1)
    have hnFT : tPtr ∉ frame := fun m => hdis tPtr hmT m
    let ch2 := ch1.insert tPtr (Function.update tRow 5 (s.reg g.rRightOut))
    have hk2 : ch2.keys = chBorn.keys := (rows_keys_insert_mem hmT1).trans hk1
    have hdis2 : ch2.Disjoint frame := fun i h1 h2 => hdis i (Finmap.mem_keys.mp (hk2 ▸ Finmap.mem_keys.mpr h1)) h2
    have hlkHS : s.heap.lookup hPtr = some hRow := by rw [hheap, Finmap.lookup_union_left hmH, rdH]
    have hheap1 : s.heap.insert hPtr (Function.update hRow 4 (s.reg g.rLeftOut)) = ch1 ∪ frame := by
      rw [hheap, rows_insert_union hnFH]
    have hlkT1 : (ch1 ∪ frame).lookup tPtr = some tRow := by rw [Finmap.lookup_union_left hmT1, rdT]
    have hheap2 : (ch1 ∪ frame).insert tPtr (Function.update tRow 5 (s.reg g.rRightOut)) = ch2 ∪ frame :=
      rows_insert_union hnFT
    refine ⟨⟨s.reg, ch2 ∪ frame⟩, ch2, ?_, rfl, rfl, hk2, hdis2, hdll2⟩
    dsimp only [linkBornEndsSc]; rw [Script.exec, hcmp]
    simp [ops, Script.exec, Atom.exec, hNH, hNT, hlkHS, hheap1, hlkT1, hheap2]

private theorem linkLeftOuterSc_exec {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chL ptL frame : Rows 12} {oldMidL headL tailL : Word}
    {leftEs bornEs rightEs : List ChunkEntry}
    (hheap : s.heap = chL ∪ frame) (hdis : chL.Disjoint frame)
    (hdllL : ChunkDLL12 tkAddr tag chL ptL .nil oldMidL headL tailL leftEs)
    (hnewH : s.reg g.rNewH = Option.elim bornEs.head? .nil (fun e => .ptr e.addr))
    (hleftOut : s.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr))
    (hrightOut : s.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr))
    (hdllH : leftEs ≠ [] → s.reg g.rDllH = headL)
    (hnil : s.reg g.rNil = .nil) :
    let midR := Option.elim (bornEs ++ rightEs).head? .nil (fun e => .ptr e.addr)
    ∃ s1 chL', (linkLeftOuterSc g).exec s = some s1 ∧
      s1.heap = chL' ∪ frame ∧
      chL'.keys = chL.keys ∧
      chL'.Disjoint frame ∧
      ChunkDLL12 tkAddr tag chL' ptL .nil midR headL tailL leftEs ∧
      s1.reg g.rDllH = (if leftEs = [] then midR else headL) ∧
      (∀ reg : Fin R, reg ≠ g.rDllH → reg ≠ g.rCurCh → s1.reg reg = s.reg reg) := by
  intro midR
  let s1a := s.put g.rCurCh midR
  have ev1a : (Script.branch (.equal g.rNewH g.rNil)
      (ops [.assignment (.copy g.rRightOut g.rCurCh)])
      (ops [.assignment (.copy g.rNewH g.rCurCh)])).exec s = some s1a := by
    cases bornEs with
    | nil =>
      have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some true := by simp [Comparison.target, hnewH, hnil]
      rw [Script.exec, hcmp]; simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hrightOut, midR, s1a]
    | cons b bs =>
      have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some false := by simp [Comparison.target, hnewH, hnil]
      rw [Script.exec, hcmp]; simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hnewH, midR, s1a]
  have hs1aLOut : s1a.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr) :=
    (Function.update_of_ne (g.ne (by decide : (15 : Fin 45) ≠ 21)) ..).trans hleftOut
  have hs1aNil : s1a.reg g.rNil = .nil :=
    (Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 21)) ..).trans hnil
  cases leftEs with
  | nil =>
    obtain ⟨rfl, rfl, hHL, hTL⟩ := hdllL
    have hcmp : (Comparison.equal g.rLeftOut g.rNil).target s1a = some true := by
      simp [Comparison.target, hs1aLOut, hs1aNil]
    let s1 := s1a.put g.rDllH midR
    refine ⟨s1, ∅, ?_, hheap, rfl, hdis, ⟨rfl, rfl, hHL, hTL⟩, by simp [s1, Store.put], ?_⟩
    · dsimp only [linkLeftOuterSc]; rw [Script.exec, ev1a, Option.bind_some, Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1, s1a]
    · intro reg h1 h21
      simp [s1, s1a, Store.put, Function.update_of_ne h1, Function.update_of_ne h21]
  | cons a as =>
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    obtain ⟨tPtr, tRow, hTL, rdT, hdllL'⟩ := hdllL.set_right hne midR
    rcases hdllL.ends with ⟨habs, _⟩ | ⟨_, _, eT, _, _, hlast, _, hTL2, _, _, _, _, _, _, _⟩
    · exact False.elim (hne habs)
    have htEq : eT.addr = tPtr := Word.ptr.inj (hTL2.symm.trans hTL)
    have hs1aLOutPtr : s1a.reg g.rLeftOut = .ptr tPtr := by rw [hs1aLOut, hlast, Option.elim_some, htEq]
    have hcmp : (Comparison.equal g.rLeftOut g.rNil).target s1a = some false := by
      simp [Comparison.target, hs1aLOutPtr, hs1aNil]
    have hmT : tPtr ∈ chL := Finmap.mem_of_lookup_eq_some rdT
    have hnFT : tPtr ∉ frame := fun m => hdis tPtr hmT m
    let chL' := chL.insert tPtr (Function.update tRow 5 midR)
    have hk' : chL'.keys = chL.keys := rows_keys_insert_mem hmT
    have hdis' : chL'.Disjoint frame := fun i h1 h2 => hdis i (Finmap.mem_keys.mp (hk' ▸ Finmap.mem_keys.mpr h1)) h2
    have hlkT : s1a.heap.lookup tPtr = some tRow := by change s.heap.lookup tPtr = _; rw [hheap, Finmap.lookup_union_left hmT, rdT]
    have hheap' : s1a.heap.insert tPtr (Function.update tRow 5 midR) = chL' ∪ frame := by
      change s.heap.insert _ _ = _; rw [hheap, rows_insert_union hnFT]
    refine ⟨⟨s1a.reg, chL' ∪ frame⟩, chL', ?_, rfl, hk', hdis', hdllL', ?_, ?_⟩
    · dsimp only [linkLeftOuterSc]; rw [Script.exec, ev1a, Option.bind_some, Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, hs1aLOutPtr, hlkT, show s1a.reg g.rCurCh = midR from Function.update_self .., hheap']
    · simp only [List.cons_ne_nil, ite_false]
      exact (Function.update_of_ne (g.ne (by decide : (1 : Fin 45) ≠ 21)) ..).trans (hdllH hne)
    · intro reg _ h21; exact Function.update_of_ne h21 ..

private theorem linkRightOuterSc_exec {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chR ptR frame : Rows 12} {oldMidR headR tailR : Word}
    {leftEs bornEs rightEs : List ChunkEntry}
    (hheap : s.heap = chR ∪ frame) (hdis : chR.Disjoint frame)
    (hdllR : ChunkDLL12 tkAddr tag chR ptR oldMidR .nil headR tailR rightEs)
    (hnewH : s.reg g.rNewH = Option.elim bornEs.head? .nil (fun e => .ptr e.addr))
    (hnewT : s.reg g.rNewT = Option.elim bornEs.getLast? .nil (fun e => .ptr e.addr))
    (hleftOut : s.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr))
    (hrightOut : s.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr))
    (hdllT : rightEs ≠ [] → s.reg g.rDllT = tailR)
    (hnil : s.reg g.rNil = .nil) :
    let midL := Option.elim (leftEs ++ bornEs).getLast? .nil (fun e => .ptr e.addr)
    ∃ s1 chR', (linkRightOuterSc g).exec s = some s1 ∧
      s1.heap = chR' ∪ frame ∧
      chR'.keys = chR.keys ∧
      chR'.Disjoint frame ∧
      ChunkDLL12 tkAddr tag chR' ptR midL .nil headR tailR rightEs ∧
      s1.reg g.rDllT = (if rightEs = [] then midL else tailR) ∧
      (∀ reg : Fin R, reg ≠ g.rDllT → reg ≠ g.rCurCh → s1.reg reg = s.reg reg) := by
  intro midL
  let s1a := s.put g.rCurCh midL
  have ev1a : (Script.branch (.equal g.rNewH g.rNil)
      (ops [.assignment (.copy g.rLeftOut g.rCurCh)])
      (ops [.assignment (.copy g.rNewT g.rCurCh)])).exec s = some s1a := by
    cases bornEs with
    | nil =>
      have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some true := by simp [Comparison.target, hnewH, hnil]
      rw [Script.exec, hcmp]; simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hleftOut, midL, s1a]
    | cons b bs =>
      have hcmp : (Comparison.equal g.rNewH g.rNil).target s = some false := by simp [Comparison.target, hnewH, hnil]
      have hgl : (leftEs ++ b :: bs).getLast? = (b :: bs).getLast? := List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)
      rw [Script.exec, hcmp]; simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hnewT, midL, hgl, s1a]
  have hs1aROut : s1a.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr) :=
    (Function.update_of_ne (g.ne (by decide : (16 : Fin 45) ≠ 21)) ..).trans hrightOut
  have hs1aNil : s1a.reg g.rNil = .nil :=
    (Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 21)) ..).trans hnil
  cases rightEs with
  | nil =>
    obtain ⟨rfl, rfl, hHR, hTR⟩ := hdllR
    have hcmp : (Comparison.equal g.rRightOut g.rNil).target s1a = some true := by
      simp [Comparison.target, hs1aROut, hs1aNil]
    let s1 := s1a.put g.rDllT midL
    refine ⟨s1, ∅, ?_, hheap, rfl, hdis, ⟨rfl, rfl, hHR, hTR⟩, by simp [s1, Store.put], ?_⟩
    · dsimp only [linkRightOuterSc]; rw [Script.exec, ev1a, Option.bind_some, Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1, s1a]
    · intro reg h2 h21
      simp [s1, s1a, Store.put, Function.update_of_ne h2, Function.update_of_ne h21]
  | cons r rs =>
    have hne : r :: rs ≠ [] := List.cons_ne_nil r rs
    obtain ⟨hPtr, hRow, hHR, rdH, hdllR'⟩ := hdllR.set_left hne midL
    rcases hdllR.ends with ⟨habs, _⟩ | ⟨eH, _, _, _, hhd, _, hHR2, _, _, _, _, _, _, _, _⟩
    · exact False.elim (hne habs)
    have hhEq : eH.addr = hPtr := Word.ptr.inj (hHR2.symm.trans hHR)
    have hs1aROutPtr : s1a.reg g.rRightOut = .ptr hPtr := by rw [hs1aROut, hhd, Option.elim_some, hhEq]
    have hcmp : (Comparison.equal g.rRightOut g.rNil).target s1a = some false := by
      simp [Comparison.target, hs1aROutPtr, hs1aNil]
    have hmH : hPtr ∈ chR := Finmap.mem_of_lookup_eq_some rdH
    have hnFH : hPtr ∉ frame := fun m => hdis hPtr hmH m
    let chR' := chR.insert hPtr (Function.update hRow 4 midL)
    have hk' : chR'.keys = chR.keys := rows_keys_insert_mem hmH
    have hdis' : chR'.Disjoint frame := fun i h1 h2 => hdis i (Finmap.mem_keys.mp (hk' ▸ Finmap.mem_keys.mpr h1)) h2
    have hlkH : s1a.heap.lookup hPtr = some hRow := by change s.heap.lookup hPtr = _; rw [hheap, Finmap.lookup_union_left hmH, rdH]
    have hheap' : s1a.heap.insert hPtr (Function.update hRow 4 midL) = chR' ∪ frame := by
      change s.heap.insert _ _ = _; rw [hheap, rows_insert_union hnFH]
    refine ⟨⟨s1a.reg, chR' ∪ frame⟩, chR', ?_, rfl, hk', hdis', hdllR', ?_, ?_⟩
    · dsimp only [linkRightOuterSc]; rw [Script.exec, ev1a, Option.bind_some, Script.exec, hcmp]
      simp [ops, Script.exec, Atom.exec, hs1aROutPtr, hlkH, show s1a.reg g.rCurCh = midL from Function.update_self .., hheap']
    · simp only [List.cons_ne_nil, ite_false]
      exact (Function.update_of_ne (g.ne (by decide : (2 : Fin 45) ≠ 21)) ..).trans (hdllT hne)
    · intro reg _ h21; exact Function.update_of_ne h21 ..

theorem spliceWindowSc_exec {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chL chBorn chR ptL ptBorn ptR frame : Rows 12}
    {oldMidL headL tailL oldMidR headR tailR : Word}
    {leftEs bornEs rightEs : List ChunkEntry}
    (hheap : s.heap = (chL ∪ chBorn ∪ chR) ∪ frame)
    (hdisLB : chL.Disjoint chBorn) (hdisLR : chL.Disjoint chR) (hdisBR : chBorn.Disjoint chR)
    (hdisChF : (chL ∪ chBorn ∪ chR).Disjoint frame)
    (hdisPtLB : ptL.Disjoint ptBorn) (hdisPtLR : ptL.Disjoint ptR) (hdisPtBR : ptBorn.Disjoint ptR)
    (hdllL : ChunkDLL12 tkAddr tag chL ptL .nil oldMidL headL tailL leftEs)
    (hdllBorn : ChunkDLL12 tkAddr tag chBorn ptBorn .nil .nil (s.reg g.rNewH) (s.reg g.rNewT) bornEs)
    (hdllR : ChunkDLL12 tkAddr tag chR ptR oldMidR .nil headR tailR rightEs)
    (hleftOut : s.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr))
    (hrightOut : s.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr))
    (hdllH : leftEs ≠ [] → s.reg g.rDllH = headL)
    (hdllT : rightEs ≠ [] → s.reg g.rDllT = tailR)
    (hnil : s.reg g.rNil = .nil) :
    ∃ s1 chL' chBorn' chR', (spliceWindowSc g).exec s = some s1 ∧
      s1.heap = (chL' ∪ chBorn' ∪ chR') ∪ frame ∧
      chL'.keys = chL.keys ∧ chBorn'.keys = chBorn.keys ∧ chR'.keys = chR.keys ∧
      chL'.Disjoint chBorn' ∧ chL'.Disjoint chR' ∧ chBorn'.Disjoint chR' ∧
      (chL' ∪ chBorn' ∪ chR').Disjoint frame ∧
      ChunkDLL12 tkAddr tag chBorn' ptBorn (s.reg g.rLeftOut) (s.reg g.rRightOut) (s.reg g.rNewH) (s.reg g.rNewT) bornEs ∧
      ChunkDLL12 tkAddr tag (chL' ∪ chBorn' ∪ chR') (ptL ∪ ptBorn ∪ ptR) .nil .nil
        (s1.reg g.rDllH) (s1.reg g.rDllT) (leftEs ++ bornEs ++ rightEs) ∧
      (∀ reg : Fin R, reg ≠ g.rDllH → reg ≠ g.rDllT → reg ≠ g.rCurCh → s1.reg reg = s.reg reg) := by
  have hdisL_F : chL.Disjoint frame := fun i h1 h2 => hdisChF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisB_F : chBorn.Disjoint frame := fun i h1 h2 => hdisChF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisR_F : chR.Disjoint frame := fun i h1 h2 => hdisChF i (Finmap.mem_union.mpr (.inr h1)) h2
  have hnewH : s.reg g.rNewH = Option.elim bornEs.head? .nil (fun e => .ptr e.addr) := by
    rcases hdllBorn.ends with ⟨rfl, _, _, hH, _⟩ | ⟨eH, _, _, _, hhd, _, hH, _⟩
    · exact hH
    · rw [hhd, Option.elim_some]; exact hH
  have hnewT : s.reg g.rNewT = Option.elim bornEs.getLast? .nil (fun e => .ptr e.addr) := by
    rcases hdllBorn.ends with ⟨rfl, _, _, _, hT⟩ | ⟨_, _, eT, _, _, hlast, _, hT, _⟩
    · exact hT
    · rw [hlast, Option.elim_some]; exact hT
  -- Step 1: `linkBornEndsSc`
  have hdisB_LRF : chBorn.Disjoint (chL ∪ chR ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisLB, hdisBR⟩, hdisB_F⟩
  have hsHeap1 : s.heap = chBorn ∪ (chL ∪ chR ∪ frame) := by
    rw [hheap]; apply Finmap.ext_lookup; intro i
    by_cases hb : i ∈ chBorn
    · have hnl : i ∉ chL := fun m => hdisLB i m hb
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)), Finmap.lookup_union_right hnl,
        Finmap.lookup_union_left hb]
    · rw [Finmap.lookup_union_right hb]
      by_cases hl : i ∈ chL
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hl)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hl)), Finmap.lookup_union_left hl,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hl)), Finmap.lookup_union_left hl]
      · by_cases hr : i ∈ chR
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hl hb),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)), Finmap.lookup_union_right hl]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hl hb) hr),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hl hr)]
  obtain ⟨s1, chBorn', ev1, hs1Reg, hs1Heap1, hkB', hdisB'_LRF, hdllBorn'⟩ :=
    linkBornEndsSc_exec g s hsHeap1 hdisB_LRF hdllBorn hnil
  have hdisLB' : chL.Disjoint chBorn' := fun i h1 h2 => hdisB'_LRF i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1))))
  have hdisB'R : chBorn'.Disjoint chR := fun i h1 h2 => hdisB'_LRF i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisB'F : chBorn'.Disjoint frame := fun i h1 h2 => hdisB'_LRF i h1 (Finmap.mem_union.mpr (.inr h2))
  -- Step 2: `linkLeftOuterSc`
  have hdisL_B'RF : chL.Disjoint (chBorn' ∪ chR ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisLB', hdisLR⟩, hdisL_F⟩
  have hs1Heap2 : s1.heap = chL ∪ (chBorn' ∪ chR ∪ frame) := by
    rw [hs1Heap1]; apply Finmap.ext_lookup; intro i
    by_cases hl : i ∈ chL
    · have hnb : i ∉ chBorn' := fun m => hdisLB' i hl m
      rw [Finmap.lookup_union_right hnb, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hl)),
        Finmap.lookup_union_left hl, Finmap.lookup_union_left hl]
    · rw [Finmap.lookup_union_right hl]
      by_cases hb : i ∈ chBorn'
      · rw [Finmap.lookup_union_left hb,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hb)), Finmap.lookup_union_left hb]
      · rw [Finmap.lookup_union_right hb]
        by_cases hr : i ∈ chR
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)), Finmap.lookup_union_right hl,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)), Finmap.lookup_union_right hb]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hl hr),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hb hr)]
  obtain ⟨s2, chL', ev2, hs2Heap2, hkL', hdisL'_B'RF, hdllL', hs2DllH, hs2Keep⟩ :=
    linkLeftOuterSc_exec g s1 hs1Heap2 hdisL_B'RF hdllL (hs1Reg ▸ hnewH) (hs1Reg ▸ hleftOut)
      (hs1Reg ▸ hrightOut) (fun hne => (congrFun hs1Reg g.rDllH).trans (hdllH hne)) (hs1Reg ▸ hnil)
  have hdisL'B' : chL'.Disjoint chBorn' := fun i h1 h2 => hdisL'_B'RF i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))
  have hdisL'R : chL'.Disjoint chR := fun i h1 h2 => hdisL'_B'RF i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisL'F : chL'.Disjoint frame := fun i h1 h2 => hdisL'_B'RF i h1 (Finmap.mem_union.mpr (.inr h2))
  -- Step 3: `linkRightOuterSc`
  have hdisR_L'B'F : chR.Disjoint (chL' ∪ chBorn' ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisL'R, rows_disjoint_comm hdisB'R⟩, hdisR_F⟩
  have hs2Heap3 : s2.heap = chR ∪ (chL' ∪ chBorn' ∪ frame) := by
    rw [hs2Heap2]; apply Finmap.ext_lookup; intro i
    by_cases hr : i ∈ chR
    · have hnl : i ∉ chL' := fun m => hdisL'R i m hr
      have hnb : i ∉ chBorn' := fun m => hdisB'R i m hr
      rw [Finmap.lookup_union_right hnl, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)),
        Finmap.lookup_union_right hnb, Finmap.lookup_union_left hr]
    · rw [Finmap.lookup_union_right hr]
      by_cases hl : i ∈ chL'
      · rw [Finmap.lookup_union_left hl,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hl)), Finmap.lookup_union_left hl]
      · rw [Finmap.lookup_union_right hl]
        by_cases hb : i ∈ chBorn'
        · rw [
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hb)), Finmap.lookup_union_left hb,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)), Finmap.lookup_union_right hl]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hb hr),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hl hb)]
  obtain ⟨s3, chR', ev3, hs3Heap3, hkR', hdisR'_L'B'F, hdllR', hs3DllT, hs3Keep⟩ :=
    linkRightOuterSc_exec g s2 hs2Heap3 hdisR_L'B'F hdllR
      ((hs2Keep g.rNewH (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rNewH).trans hnewH))
      ((hs2Keep g.rNewT (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rNewT).trans hnewT))
      ((hs2Keep g.rLeftOut (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rLeftOut).trans hleftOut))
      ((hs2Keep g.rRightOut (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rRightOut).trans hrightOut))
      (fun hne => (hs2Keep g.rDllT (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rDllT).trans (hdllT hne)))
      ((hs2Keep g.rNil (g.ne (by decide)) (g.ne (by decide))).trans ((congrFun hs1Reg g.rNil).trans hnil))
  have hdisL'R' : chL'.Disjoint chR' := fun i h1 h2 => hdisR'_L'B'F i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1))))
  have hdisB'R' : chBorn'.Disjoint chR' := fun i h1 h2 => hdisR'_L'B'F i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))
  have hdisR'F : chR'.Disjoint frame := fun i h1 h2 => hdisR'_L'B'F i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisAllF : (chL' ∪ chBorn' ∪ chR').Disjoint frame :=
    rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisL'F, hdisB'F⟩, hdisR'F⟩
  have hs3HeapFin : s3.heap = (chL' ∪ chBorn' ∪ chR') ∪ frame := by
    rw [hs3Heap3]; apply Finmap.ext_lookup; intro i
    by_cases hr : i ∈ chR'
    · have hnlb : i ∉ chL' ∪ chBorn' := fun m => (Finmap.mem_union.mp m).elim (fun h1 => hdisL'R' i h1 hr) (fun h2 => hdisB'R' i h2 hr)
      rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)),
        Finmap.lookup_union_right hnlb]
    · rw [Finmap.lookup_union_right hr]
      by_cases hlb : i ∈ chL' ∪ chBorn'
      · rw [Finmap.lookup_union_left hlb, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hlb)),
          Finmap.lookup_union_left hlb]
      · rw [Finmap.lookup_union_right hlb,
          Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hlb hr)]
  -- Join `chL'`, `chBorn'`, `chR'` via two calls to `ChunkDLL12.join_append`
  have hmidLB : Option.elim (leftEs ++ bornEs).getLast? .nil (fun e => .ptr e.addr) =
      Option.elim bornEs.getLast? (s.reg g.rLeftOut) (fun e => .ptr e.addr) := by
    rw [hleftOut]; cases bornEs with
    | nil => simp
    | cons b bs =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs), List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
      rfl
  have hdllBR := ChunkDLL12.join_append hdisB'R' hdisPtBR (rightW := .nil) (leftW := s.reg g.rLeftOut)
    (L := bornEs) (R := rightEs) (by rw [← hrightOut]; exact hdllBorn') (by rw [← hmidLB]; exact hdllR')
  have hdllAllRaw := ChunkDLL12.join_append (L := leftEs) (R := bornEs ++ rightEs) (rightW := .nil)
    (rows_disjoint_union_right.mpr ⟨hdisL'B', hdisL'R'⟩)
    (rows_disjoint_union_right.mpr ⟨hdisPtLB, hdisPtLR⟩)
    hdllL' (hleftOut ▸ hdllBR)
  have hheadEq : (if leftEs = [] then (if bornEs = [] then headR else s.reg g.rNewH) else headL) = s3.reg g.rDllH := by
    rw [hs3Keep g.rDllH (g.ne (by decide)) (g.ne (by decide)), hs2DllH]
    by_cases hL : leftEs = []
    · simp only [hL, ite_true]
      cases bornEs with
      | nil =>
        rcases hdllR'.ends with ⟨rfl, _, _, hHR, _⟩ | ⟨eH, _, _, _, hhd, _, hHR, _⟩
        · simpa using hHR
        · simp [hhd, hHR]
      | cons b bs => simp [hnewH]
    · simp [hL]
  have htailEq : (if bornEs ++ rightEs = [] then tailL else (if rightEs = [] then s.reg g.rNewT else tailR)) = s3.reg g.rDllT := by
    rw [hs3DllT]
    by_cases hR : rightEs = []
    · subst hR; simp only [List.append_nil, ite_true]
      cases bornEs with
      | nil =>
        rcases hdllL'.ends with ⟨rfl, _, _, _, hTL⟩ | ⟨_, _, eT, _, _, hlast, _, hTL, _⟩
        · simpa using hTL
        · simp [hlast, hTL]
      | cons b bs =>
        simp only [List.cons_ne_nil, ite_false]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs), hnewT]
    · have hne : bornEs ++ rightEs ≠ [] := by intro h; exact hR (List.append_eq_nil_iff.mp h).2
      simp [hR, hne]
  have hdllAll : ChunkDLL12 tkAddr tag (chL' ∪ chBorn' ∪ chR') (ptL ∪ ptBorn ∪ ptR) .nil .nil
      (s3.reg g.rDllH) (s3.reg g.rDllT) (leftEs ++ bornEs ++ rightEs) := by
    rw [rows_union_assoc chL' chBorn' chR', rows_union_assoc ptL ptBorn ptR,
      List.append_assoc, ← hheadEq, ← htailEq]
    exact hdllAllRaw
  refine ⟨s3, chL', chBorn', chR', ?_, hs3HeapFin, hkL', hkB', hkR',
    hdisL'B', hdisL'R', hdisB'R', hdisAllF, hdllBorn', hdllAll, ?_⟩
  · dsimp only [spliceWindowSc]; simp [Script.exec, ev1, ev2, ev3]
  · intro reg h1 h2 h21
    rw [hs3Keep reg h2 h21, hs2Keep reg h1 h21, congrFun hs1Reg reg]

/-- Set `rStopCh := rRightOut` and `rCurCh := if rNewH = rNil then rRightOut else rNewH`. -/
def prepBornRangeSc {R : ℕ} (g : ChunkRegs R) : Script R 12 :=
  .seq (ops [.assignment (.copy g.rRightOut g.rStopCh)])
    (.branch (.equal g.rNewH g.rNil)
      (ops [.assignment (.copy g.rRightOut g.rCurCh)])
      (ops [.assignment (.copy g.rNewH g.rCurCh)]))

theorem prepBornRangeSc_cost {R : ℕ} (g : ChunkRegs R) : (prepBornRangeSc g).cost ≤ 6 := by
  simp [prepBornRangeSc, ops, Script.cost]

/-- Part C: splice `bornEs` into the chunk DLL, insert `bornEs` into the RB-tree,
and emit `RecordKeys.describe` reports for `bornEs` into `callRows`. -/
def spliceInsertDescribe12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  .seq g.rT0 ((spliceWindowSc g).code g.rT0)
    (.seq g.rT0 ((prepBornRangeSc g).code g.rT0)
      (.seq g.rT0 (insertDLLIntoRB12 g)
        (.seq g.rT0 ((prepBornRangeSc g).code g.rT0)
          (buildDescribe12 g.callRegs))))

theorem spliceInsertDescribe12_runs {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {rbRows3 chL chBorn chR ptL ptBorn ptR callRows1 tickets restFrame : Rows 12}
    {rbTree3 : Tree} {order1 : List ℕ}
    {oldMidL headL tailL oldMidR headR tailR : Word}
    {esOld leftEs bornEs rightEs : List ChunkEntry}
    (hheap : s.heap = (chL ∪ chBorn ∪ chR) ∪ (rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) ∪ callRows1 ∪ (tickets ∪ restFrame)))
    -- Disjointness across all 8 sub-heaps
    (hdisLB : chL.Disjoint chBorn) (hdisLR : chL.Disjoint chR) (hdisBR : chBorn.Disjoint chR)
    (hdisPtLB : ptL.Disjoint ptBorn) (hdisPtLR : ptL.Disjoint ptR) (hdisPtBR : ptBorn.Disjoint ptR)
    (hdisCh_Rest : (chL ∪ chBorn ∪ chR).Disjoint (rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) ∪ callRows1 ∪ (tickets ∪ restFrame)))
    (hdisR_Pt : rbRows3.Disjoint (ptL ∪ ptBorn ∪ ptR))
    (hdisR_C1 : rbRows3.Disjoint callRows1) (hdisR_TF : rbRows3.Disjoint (tickets ∪ restFrame))
    (hdisPt_C1 : (ptL ∪ ptBorn ∪ ptR).Disjoint callRows1) (hdisPt_TF : (ptL ∪ ptBorn ∪ ptR).Disjoint (tickets ∪ restFrame))
    (hdisC1_TF : callRows1.Disjoint (tickets ∪ restFrame)) (hdisT_F : tickets.Disjoint restFrame)
    -- DLLs & RB tree state
    (hdllL : ChunkDLL12 tkAddr tag chL ptL .nil oldMidL headL tailL leftEs)
    (hdllBorn : ChunkDLL12 tkAddr tag chBorn ptBorn .nil .nil (s.reg g.rNewH) (s.reg g.rNewT) bornEs)
    (hdllR : ChunkDLL12 tkAddr tag chR ptR oldMidR .nil headR tailR rightEs)
    (hndOld : (esOld.map ChunkEntry.addr).Nodup)
    (hsubOld : ∀ e ∈ leftEs ++ rightEs, e ∈ esOld)
    (hpwNew : ((leftEs ++ bornEs ++ rightEs).map ChunkEntry.key).Pairwise (· < ·))
    (htkNew : ∀ e ∈ leftEs ++ bornEs ++ rightEs, ∀ q ∈ e.pts, tkAddr (tag q) ∈ tickets.keys)
    (hcl6 : Closed6 tickets.keys tickets)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hbornIn : ∀ e ∈ bornEs, ∀ q ∈ e.pts, tag q ∈ lineSet)
    (hleftPtIn : ∀ q ∈ leftEs.getLast?.map ChunkEntry.last, tag q ∈ lineSet)
    (hrightPtIn : ∀ q ∈ rightEs.head?.map ChunkEntry.first, tag q ∈ lineSet)
    (hrbK : rbRows3.keys = names rbTree3) (hst : Stored (Barrier.projectN 8 rbRows3) rbTree3)
    (hsep : Separate rbTree3) (hen : ExtraNil4 rbRows3)
    (href : References ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset rbTree3)
    (hdisIdsLR : Disjoint ((leftEs ++ rightEs).map ChunkEntry.addr).toFinset (names rbTree3))
    (hwfOld : (contents id rbTree3).WF (compareOn (chKey esOld)))
    (htoL3 : (contents id rbTree3).toList = (leftEs ++ rightEs).map (fun e => Word.ptr e.addr))
    (hpool1 : CallPool12 tickets callRows1 (s.reg g.rAr) order1)
    (hrb : s.reg g.rRbRoot = root rbTree3)
    (hleftOut : s.reg g.rLeftOut = Option.elim leftEs.getLast? .nil (fun e => .ptr e.addr))
    (hrightOut : s.reg g.rRightOut = Option.elim rightEs.head? .nil (fun e => .ptr e.addr))
    (hleftTk : s.reg g.rLeftTk = Option.elim leftEs.getLast? .nil (fun e => .ptr (tkAddr (tag e.last))))
    (hrightTk : s.reg g.rRightTk = Option.elim rightEs.head? .nil (fun e => .ptr (tkAddr (tag e.first))))
    (hdllH : leftEs ≠ [] → s.reg g.rDllH = headL)
    (hdllT : rightEs ≠ [] → s.reg g.rDllT = tailR)
    (hnil : s.reg g.rNil = .nil) :
    let esNew := leftEs ++ bornEs ++ rightEs
    let bornCs := bornEs.map ChunkEntry.pts
    ∃ t ownRows' callRows' order' work,
      (spliceInsertDescribe12 g).Runs s t work
        (s.size + 4 * bornEs.length + 3 * totalPts bornCs + 2) ∧
      work ≤ bornEs.length * (insertionRate * (2 * Nat.log2 (esNew.length + 1) + 3) + 250) +
        190 * totalPts bornCs + 70 ∧
      t.heap = ownRows' ∪ callRows' ∪ (tickets ∪ restFrame) ∧
      ownRows'.Disjoint callRows' ∧ ownRows'.Disjoint (tickets ∪ restFrame) ∧ callRows'.Disjoint (tickets ∪ restFrame) ∧
      ChunkTreeRep12 tkAddr tag tickets.keys (t.reg g.rRbRoot) (t.reg g.rDllH) (t.reg g.rDllT)
        (esNew.map ChunkEntry.pts) ownRows' ∧
      CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
      callRows'.keys.card = callRows1.keys.card + 3 * (totalPts bornCs + bornCs.length) ∧
      (∀ i row, callRows1.lookup i = some row → callRows'.lookup i = some row) ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows' (t.reg g.rRepH)
        ((Sentinels.Symbolic.RecordKeys.describe
          ((leftEs.getLast?.map ChunkEntry.last).map (Row.ofPoint tag))
          ((rightEs.head?.map ChunkEntry.first).map (Row.ofPoint tag))
          (bornCs.map (List.map (Row.ofPoint tag)))).ret) ∧
      t.reg g.rNil = .nil ∧
      (∀ reg : Fin R, (∀ i : Fin 45, reg ≠ g.reg i) → t.reg reg = s.reg reg) ∧
      t.reg g.rH = s.reg g.rH ∧ t.reg g.rSrc = s.reg g.rSrc ∧ t.reg g.rTgtTk = s.reg g.rTgtTk ∧
      t.reg g.rGoneH = s.reg g.rGoneH ∧ t.reg g.rGoneT = s.reg g.rGoneT := by
  intro esNew bornCs
  -- Step 1: `spliceWindowSc`
  obtain ⟨s1, chL', chBorn', chR', ev1, hs1HeapRaw, hkL', hkB', hkR', hdisL'B', hdisL'R', hdisB'R',
      hdisCh'_Rest, hdllBorn', hdllAll, hs1Keep⟩ :=
    spliceWindowSc_exec g s hheap hdisLB hdisLR hdisBR hdisCh_Rest hdisPtLB hdisPtLR hdisPtBR
      hdllL hdllBorn hdllR hleftOut hrightOut hdllH hdllT hnil
  have step1 := ((spliceWindowSc g).sound g.rT0 ev1).1
  have hcost1 := spliceWindowSc_cost g
  have hs1Sz : s1.size = s.size := by
    have hkCh : (chL' ∪ chBorn' ∪ chR').keys = (chL ∪ chBorn ∪ chR).keys := by
      simp [Finmap.keys_union, hkL', hkB', hkR']
    unfold PointerMachine.Store.size
    rw [hs1HeapRaw, rows_union_card hdisCh'_Rest, hkCh, hheap, rows_union_card hdisCh_Rest]
  -- Prepare `prepBornRangeSc` helper
  let chAll := chL' ∪ chBorn' ∪ chR'
  let ptAll := ptL ∪ ptBorn ∪ ptR
  let stopW : Word := Option.elim rightEs.head? .nil (fun e => .ptr e.addr)
  let curW : Word := Option.elim (bornEs ++ rightEs).head? .nil (fun e => .ptr e.addr)
  have hnewH : s.reg g.rNewH = Option.elim bornEs.head? .nil (fun e => .ptr e.addr) := by
    rcases hdllBorn.ends with ⟨rfl, _, _, hH, _⟩ | ⟨eH, _, _, _, hhd, _, hH, _⟩
    · exact hH
    · rw [hhd, Option.elim_some]; exact hH
  have hcurEq : (if s.reg g.rNewH = .nil then stopW else s.reg g.rNewH) = curW := by
    cases bornEs with
    | nil => simp [hnewH, curW, stopW]
    | cons b bs => simp [hnewH, curW]
  have hexecPrep : ∀ st : PointerMachine.Store R 12,
      st.reg g.rRightOut = stopW → st.reg g.rNewH = s.reg g.rNewH → st.reg g.rNil = .nil →
      (prepBornRangeSc g).exec st = some ((st.put g.rStopCh stopW).put g.rCurCh curW) := fun st hRO hNH hZ => by
    let sta := st.put g.rStopCh stopW
    have eva : (ops [.assignment (.copy g.rRightOut g.rStopCh)] : Script R 12).exec st = some sta := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hRO, sta]
    have hstaNH : sta.reg g.rNewH = s.reg g.rNewH := (Function.update_of_ne (g.ne (by decide : (17 : Fin 45) ≠ 22)) ..).trans hNH
    have hstaRO : sta.reg g.rRightOut = stopW := (Function.update_of_ne (g.ne (by decide : (16 : Fin 45) ≠ 22)) ..).trans hRO
    have hstaZ : sta.reg g.rNil = .nil := (Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 22)) ..).trans hZ
    dsimp only [prepBornRangeSc]; rw [Script.exec, eva, Option.bind_some]
    by_cases hbn : s.reg g.rNewH = .nil
    · have hbr : (Comparison.equal g.rNewH g.rNil).target sta = some true := by simp [Comparison.target, hstaNH, hstaZ, hbn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hstaRO, Option.bind_some]
      simp [← hcurEq, hbn, sta]
    · have hbr : (Comparison.equal g.rNewH g.rNil).target sta = some false := by simp [Comparison.target, hstaNH, hstaZ, hbn]
      rw [Script.exec, hbr]; simp only [ops, Script.exec, Atom.exec, Assignment.eval, hstaNH, Option.bind_some]
      simp [← hcurEq, hbn, sta]
  -- Step 2: `prepBornRangeSc` + `insertDLLIntoRB12`
  let s2 := (s1.put g.rStopCh stopW).put g.rCurCh curW
  have ev2 : (prepBornRangeSc g).exec s1 = some s2 :=
    hexecPrep s1 ((hs1Keep g.rRightOut (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hrightOut)
      (hs1Keep g.rNewH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
      ((hs1Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil)
  have step2 := ((prepBornRangeSc g).sound g.rT0 ev2).1
  have hcost2 := prepBornRangeSc_cost g
  have hdisCh_R : chAll.Disjoint rbRows3 := fun i h1 h2 => hdisCh'_Rest i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))))
  have hdisCh_Pt : chAll.Disjoint ptAll := fun i h1 h2 => hdisCh'_Rest i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))))
  have hdisCh_C1 : chAll.Disjoint callRows1 := fun i h1 h2 => hdisCh'_Rest i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisCh_TF : chAll.Disjoint (tickets ∪ restFrame) := fun i h1 h2 => hdisCh'_Rest i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR_T : rbRows3.Disjoint tickets := fun i h1 h2 => hdisR_TF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR_F : rbRows3.Disjoint restFrame := fun i h1 h2 => hdisR_TF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisPt_T : ptAll.Disjoint tickets := fun i h1 h2 => hdisPt_TF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisPt_F : ptAll.Disjoint restFrame := fun i h1 h2 => hdisPt_TF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisCh_T : chAll.Disjoint tickets := fun i h1 h2 => hdisCh_TF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisCh_F : chAll.Disjoint restFrame := fun i h1 h2 => hdisCh_TF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisC1_T : callRows1.Disjoint tickets := fun i h1 h2 => hdisC1_TF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisC1_F : callRows1.Disjoint restFrame := fun i h1 h2 => hdisC1_TF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR_Pay : rbRows3.Disjoint (chAll ∪ ptAll ∪ tickets) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisCh_R, hdisR_Pt⟩, hdisR_T⟩
  have hdisR_CF : rbRows3.Disjoint (callRows1 ∪ restFrame) := rows_disjoint_union_right.mpr ⟨hdisR_C1, hdisR_F⟩
  have hdisPay_CF : (chAll ∪ ptAll ∪ tickets).Disjoint (callRows1 ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_C1, hdisPt_C1⟩, rows_disjoint_comm hdisC1_T⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_F, hdisPt_F⟩, hdisT_F⟩⟩
  have hs2HeapRB : s2.heap = rbRows3 ∪ (chAll ∪ ptAll ∪ tickets) ∪ (callRows1 ∪ restFrame) := by
    change s1.heap = _; rw [hs1HeapRaw]
    have swap {x y : Rows 12} (hxy : x.Disjoint y) (z : Rows 12) :
        x ∪ (y ∪ z) = y ∪ (x ∪ z) := by rw [← rows_union_assoc, rows_union_comm hxy, rows_union_assoc]
    change chAll ∪ (rbRows3 ∪ ptAll ∪ callRows1 ∪ (tickets ∪ restFrame)) = _
    simp only [rows_union_assoc]
    rw [swap hdisCh_R, swap hdisC1_T]
  have hrefNew : References (esNew.map ChunkEntry.addr).toFinset rbTree3 :=
    references_of_toList fun w hw => by
      rw [htoL3] at hw; obtain ⟨e, he, hwe⟩ := List.mem_map.mp hw
      refine ⟨e.addr, List.mem_toFinset.mpr (List.mem_map_of_mem ?_), hwe.symm⟩
      rcases List.mem_append.mp he with hL | hR
      · exact List.mem_append_left _ (List.mem_append_left _ hL)
      · exact List.mem_append_right _ hR
  have hdisIdsNew : Disjoint (esNew.map ChunkEntry.addr).toFinset (names rbTree3) := by
    rw [Finset.disjoint_left]; intro a ha hmem
    have haCh : a ∈ chAll := Finmap.mem_keys.mp (hdllAll.keys_eq.1.symm ▸ ha)
    exact hdisCh_R a haCh (Finmap.mem_keys.mp (hrbK.symm ▸ hmem))
  have hwfNew : (contents id rbTree3).WF (compareOn (chKey esNew)) :=
    rb_wf_congr hwfOld fun w hw => by
      rw [htoL3] at hw; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      have h1 : chKey esOld (.ptr e.addr) = e.key := chKey_of_mem hndOld (hsubOld e he)
      have heNew : e ∈ esNew := by
        rcases List.mem_append.mp he with hL | hR
        · exact List.mem_append_left _ (List.mem_append_left _ hL)
        · exact List.mem_append_right _ hR
      have h2 : chKey esNew (.ptr e.addr) = e.key := chKey_of_mem hdllAll.keys_eq.2.1 heNew
      exact h1.trans h2.symm
  have hs2Rb : s2.reg g.rRbRoot = root rbTree3 :=
    (Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
      ((hs1Keep g.rRbRoot (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hrb))
  have hs2Cur : s2.reg g.rCurCh = curW := Function.update_self ..
  have hs2Stop : s2.reg g.rStopCh = stopW := by simp [s2, Store.put, Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 21))]
  have hs2Nil : s2.reg g.rNil = .nil :=
    (Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
      ((hs1Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil))
  obtain ⟨s3, rbRows', rbTree', wIns, step3, hwIns, hs3Rb, hs3HeapRB, hdisR'_Pay, hdisR'_CF,
      hrbK', hst', hsep', hen', href', hdisIds', hwf', htoL', hs3Keep⟩ :=
    insertDLLIntoRB12_runs g s2 (L := leftEs) (M := bornEs) (Rlist := rightEs) rfl
      hdisPay_CF hdllAll htkNew hcl6 hpwNew rfl hs2HeapRB hdisR_Pay hdisR_CF
      hrbK hst hsep hen hrefNew hdisIdsNew hwfNew htoL3 hs2Rb hs2Cur hs2Stop hs2Nil
  -- Step 3: `prepBornRangeSc` + `buildDescribe12 g.callRegs`
  let s4 := (s3.put g.rStopCh stopW).put g.rCurCh curW
  have hs3ROut : s3.reg g.rRightOut = stopW :=
    (hs3Keep g.rRightOut (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (fun i => (g.rbBank_ne_of_lt26 i 16 (by decide)).symm)).trans
      ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
        ((hs1Keep g.rRightOut (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hrightOut)))
  have hs3NewH : s3.reg g.rNewH = s.reg g.rNewH :=
    (hs3Keep g.rNewH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (fun i => (g.rbBank_ne_of_lt26 i 17 (by decide)).symm)).trans
      ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
        (hs1Keep g.rNewH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))
  have hs3Nil : s3.reg g.rNil = .nil :=
    (hs3Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans hs2Nil
  have ev4 : (prepBornRangeSc g).exec s3 = some s4 := hexecPrep s3 hs3ROut hs3NewH hs3Nil
  have step4 := ((prepBornRangeSc g).sound g.rT0 ev4).1
  have hcost4 := prepBornRangeSc_cost g
  let ownRows' := rbRows' ∪ chAll ∪ ptAll
  have hdisR'_Ch : rbRows'.Disjoint chAll := fun i h1 h2 => hdisR'_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))
  have hdisR'_Pt : rbRows'.Disjoint ptAll := fun i h1 h2 => hdisR'_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisR'_T : rbRows'.Disjoint tickets := fun i h1 h2 => hdisR'_Pay i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR'_C1 : rbRows'.Disjoint callRows1 := fun i h1 h2 => hdisR'_CF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR'_F : rbRows'.Disjoint restFrame := fun i h1 h2 => hdisR'_CF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisOwn'_C1 : ownRows'.Disjoint callRows1 :=
    rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR'_C1, hdisCh_C1⟩, hdisPt_C1⟩
  have hdisOwn'_TF : ownRows'.Disjoint (tickets ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR'_T, hdisCh_T⟩, hdisPt_T⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR'_F, hdisCh_F⟩, hdisPt_F⟩⟩
  have hdisC1_OwnTF : callRows1.Disjoint (ownRows' ∪ (tickets ∪ restFrame)) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisOwn'_C1, hdisC1_TF⟩
  have hs4HeapCall : s4.heap = callRows1 ∪ (ownRows' ∪ (tickets ∪ restFrame)) := by
    change s3.heap = _; rw [hs3HeapRB]
    apply Finmap.ext_lookup; intro i
    by_cases hc : i ∈ callRows1
    · have hnr : i ∉ rbRows' := fun m => hdisR'_C1 i m hc
      have hnp : i ∉ chAll ∪ ptAll ∪ tickets := fun m => hdisPay_CF i m (Finmap.mem_union.mpr (.inl hc))
      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnr hnp),
        Finmap.lookup_union_left hc, Finmap.lookup_union_left hc]
    · rw [Finmap.lookup_union_right hc]
      by_cases hr : i ∈ rbRows'
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
      · by_cases hch : i ∈ chAll
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hch)))))),
            Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hch)),
            Finmap.lookup_union_left hch,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hch)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hch)), Finmap.lookup_union_right hr]
        · by_cases hpt : i ∈ ptAll
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpt)))))),
              Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
              Finmap.lookup_union_right hch,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr hch)]
          · have hnOwn : i ∉ ownRows' := fun m =>
              (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hr hch) hpt
            rw [Finmap.lookup_union_right hnOwn]
            by_cases ht : i ∈ tickets
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr ht)))),
                Finmap.lookup_union_right hr, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hch hpt),
                Finmap.lookup_union_left ht]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hch hpt) ht),
                Finmap.lookup_union_right hc, Finmap.lookup_union_right ht]
  have htkSub : ∀ i row, tickets.lookup i = some row → (ownRows' ∪ (tickets ∪ restFrame)).lookup i = some row := by
    intro i row rd
    have hmT : i ∈ tickets := Finmap.mem_of_lookup_eq_some rd
    have hnOwn : i ∉ ownRows' := fun m => hdisOwn'_TF i m (Finmap.mem_union.mpr (.inl hmT))
    rw [Finmap.lookup_union_right hnOwn, Finmap.lookup_union_left hmT, rd]
  have hdisB'PtB : chBorn'.Disjoint ptBorn := fun i h1 h2 =>
    hdisCh_Pt i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))
      (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hstopBorn : ∀ a, stopW = .ptr a → a ∉ chBorn'.keys := fun a ha hm => by
    cases rightEs with
    | nil => simp [stopW] at ha
    | cons r rs =>
      simp only [stopW, List.head?_cons, Option.elim_some] at ha
      obtain rfl := Word.ptr.inj ha
      have hrInR : r.addr ∈ chR' := Finmap.mem_keys.mp (hkR' ▸ hdllR.keys_eq.1.symm ▸ List.mem_toFinset.mpr (.head _))
      exact hdisB'R' r.addr (Finmap.mem_keys.mp hm) hrInR
  have hsliceBorn : ChunkSlice12 tkAddr tag (ownRows' ∪ (tickets ∪ restFrame)) stopW (s4.reg g.callRegs.rCurCh) bornCs := by
    have hcur4 : s4.reg g.callRegs.rCurCh = (if bornEs = [] then stopW else s.reg g.rNewH) := by
      change s4.reg g.rCurCh = _; rw [show s4.reg g.rCurCh = curW from Function.update_self .., ← hcurEq]
      cases bornEs with
      | nil => simp [hnewH]
      | cons b bs => simp [hnewH]
    rw [hcur4]
    have hd := hdllBorn'
    rw [hrightOut] at hd
    refine (hd.slice_self hdisB'PtB hstopBorn).mono fun i r rd => ?_
    by_cases hcb : i ∈ chBorn'
    · rw [Finmap.lookup_union_left hcb] at rd
      have hnr : i ∉ rbRows' := fun m => hdisR'_Ch i m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcb))))
      have hnl : i ∉ chL' := fun m => hdisL'B' i m hcb
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcb)))))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcb)))))),
        Finmap.lookup_union_right hnr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcb)),
        Finmap.lookup_union_right hnl, rd]
    · rw [Finmap.lookup_union_right hcb] at rd
      have hpb : i ∈ ptBorn := Finmap.mem_of_lookup_eq_some rd
      have hnrc : i ∉ rbRows' ∪ chAll := fun m => (Finmap.mem_union.mp m).elim
        (fun h1 => hdisR'_Pt i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))))
        (fun h2 => hdisCh_Pt i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))))
      have hnpl : i ∉ ptL := fun m => hdisPtLB i m hpb
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))))),
        Finmap.lookup_union_right hnrc, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpb)),
        Finmap.lookup_union_right hnpl, rd]
  have hs4Keep2 : ∀ reg : Fin R, reg ≠ g.rCurCh → reg ≠ g.rStopCh → s4.reg reg = s3.reg reg := fun reg h21 h22 =>
    (Function.update_of_ne h21 ..).trans (Function.update_of_ne h22 ..)
  have hs4Ar : s4.reg g.callRegs.rAr = s.reg g.rAr :=
    (hs4Keep2 g.rAr (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 5 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))))))
  have hs4Nil : s4.reg g.callRegs.rNil = .nil :=
    (hs4Keep2 g.rNil (g.ne (by decide)) (g.ne (by decide))).trans hs3Nil
  have hs4Stop : s4.reg g.callRegs.rStopCh = stopW := by
    change s4.reg g.rStopCh = stopW
    simp [s4, Store.put, Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 21))]
  have hs4DLeft : s4.reg g.callRegs.rDLeft = Option.elim (leftEs.getLast?.map ChunkEntry.last) .nil (fun q => .ptr (tkAddr (tag q))) := by
    have h1 : s4.reg g.rLeftTk = s.reg g.rLeftTk :=
      (hs4Keep2 g.rLeftTk (g.ne (by decide)) (g.ne (by decide))).trans
        ((hs3Keep g.rLeftTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (fun i => (g.rbBank_ne_of_lt26 i 24 (by decide)).symm)).trans
          ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
            (hs1Keep g.rLeftTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))))))
    change s4.reg g.rLeftTk = _; rw [h1, hleftTk]
    cases leftEs.getLast? <;> rfl
  have hs4DRight : s4.reg g.callRegs.rDRight = Option.elim (rightEs.head?.map ChunkEntry.first) .nil (fun q => .ptr (tkAddr (tag q))) := by
    have h1 : s4.reg g.rRightTk = s.reg g.rRightTk :=
      (hs4Keep2 g.rRightTk (g.ne (by decide)) (g.ne (by decide))).trans
        ((hs3Keep g.rRightTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (fun i => (g.rbBank_ne_of_lt26 i 25 (by decide)).symm)).trans
          ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
            (hs1Keep g.rRightTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))))))
    change s4.reg g.rRightTk = _; rw [h1, hrightTk]
    cases rightEs.head? <;> rfl
  obtain ⟨s5, callRows', order', wDesc, step5, hwDesc, hs5HeapCall, hdis5Call, hpool', hcardC', hpresC', hreps, hs5Keep⟩ :=
    buildDescribe12_runs g.callRegs s4 (l := leftEs.getLast?.map ChunkEntry.last) (r := rightEs.head?.map ChunkEntry.first)
      hs4HeapCall hdisC1_OwnTF htkSub htkPts (hs4Ar.symm ▸ hpool1) hs4Nil hs4Stop hsliceBorn
      (fun c hc q hq => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact hbornIn e he q hq)
      hleftPtIn hrightPtIn
      (by rw [hs4DLeft]; cases leftEs.getLast?.map ChunkEntry.last <;> rfl)
      (by rw [hs4DRight]; cases rightEs.head?.map ChunkEntry.first <;> rfl)
  have hfull : (spliceInsertDescribe12 g).Runs s s5 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2
      (Routine.seq_runs g.rT0 step3 (Routine.seq_runs g.rT0 step4 step5)))
  have hkeepCall : ∀ j : Fin 45, (∀ k : Fin 27, j ≠ ChunkRegs.callIdx k) → s5.reg (g.reg j) = s4.reg (g.reg j) := fun j hj =>
    hs5Keep (g.reg j)
      (g.ne (hj 1)) (g.ne (hj 2)) (g.ne (hj 4)) (g.ne (hj 6)) (g.ne (hj 7))
      (g.ne (hj 8)) (g.ne (hj 9)) (g.ne (hj 10)) (g.ne (hj 11)) (g.ne (hj 12))
      (g.ne (hj 13)) (g.ne (hj 14)) (g.ne (hj 15)) (g.ne (hj 16)) (g.ne (hj 17))
      (g.ne (hj 18)) (g.ne (hj 19)) (g.ne (hj 20)) (g.ne (hj 21)) (g.ne (hj 22))
      (g.ne (hj 23)) (g.ne (hj 24)) (g.ne (hj 25)) (g.ne (hj 26))
  have hs5Rb : s5.reg g.rRbRoot = root rbTree' :=
    (hkeepCall 0 (by decide)).trans ((hs4Keep2 g.rRbRoot (g.ne (by decide)) (g.ne (by decide))).trans hs3Rb)
  have hs5DllH : s5.reg g.rDllH = s1.reg g.rDllH :=
    (hkeepCall 1 (by decide)).trans ((hs4Keep2 g.rDllH (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rDllH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 1 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans (Function.update_of_ne (g.ne (by decide)) ..))))
  have hs5DllT : s5.reg g.rDllT = s1.reg g.rDllT :=
    (hkeepCall 2 (by decide)).trans ((hs4Keep2 g.rDllT (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rDllT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 2 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans (Function.update_of_ne (g.ne (by decide)) ..))))
  have htreeRep : ChunkTreeRep12 tkAddr tag tickets.keys (s5.reg g.rRbRoot) (s5.reg g.rDllH) (s5.reg g.rDllT)
      (esNew.map ChunkEntry.pts) ownRows' :=
    ⟨rbRows', chAll, ptAll, rbTree', esNew, rfl, hdisR'_Ch, hdisR'_Pt, hdisCh_Pt, rfl, htkNew, hpwNew,
      hs5DllH.symm ▸ hs5DllT.symm ▸ hdllAll, hs5Rb, hrbK', hst', hsep', hen', href', hdisIds', hwf', htoL'⟩
  have hdisOwn'_Call' : ownRows'.Disjoint callRows' := fun i h1 h2 => hdis5Call i h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisCall'_TF : callRows'.Disjoint (tickets ∪ restFrame) := fun i h1 h2 => hdis5Call i h1 (Finmap.mem_union.mpr (.inr h2))
  have hs5Heap : s5.heap = ownRows' ∪ callRows' ∪ (tickets ∪ restFrame) := by
    rw [hs5HeapCall, ← rows_union_assoc callRows' ownRows' (tickets ∪ restFrame),
      rows_union_comm (rows_disjoint_comm hdisOwn'_Call')]
  have hbornLen : bornCs.length = bornEs.length := List.length_map ..
  have hs3SzLe : s3.size ≤ s.size + bornEs.length + 2 := by
    have h1 := step3.output_size; change s3.size ≤ s1.size + bornEs.length + 2 at h1; rw [hs1Sz] at h1; exact h1
  refine ⟨s5, ownRows', callRows', order', _,
    hfull.mono le_rfl (by
      have hs2Sz : s2.size = s1.size := rfl
      have hs4Sz : s4.size = s3.size := rfl
      rw [hbornLen] at step5
      omega),
    by
      rw [hbornLen] at hwDesc
      have hmul : bornEs.length * (insertionRate * (2 * (esNew.length + 1).log2 + 3) + 56) +
          190 * bornEs.length ≤
          bornEs.length * (insertionRate * (2 * (esNew.length + 1).log2 + 3) + 250) := by nlinarith
      dsimp only [esNew] at hmul ⊢
      omega,
    hs5Heap, hdisOwn'_Call', hdisOwn'_TF, hdisCall'_TF, htreeRep, hpool', hcardC', hpresC', hreps,
    (hs5Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs4Nil,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro reg hall
    rw [hs5Keep reg (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _)
        (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _)
        (hall _) (hall _) (hall _) (hall _) (hall _)]
    rw [hs4Keep2 reg (hall 21) (hall 22)]
    rw [hs3Keep reg (hall 0) (hall 21) (hall 43) (hall 44) (fun i => hall ⟨26 + i.val, by omega⟩)]
    dsimp only [s2, Store.put]
    rw [Function.update_of_ne (show reg ≠ g.rCurCh from hall 21), Function.update_of_ne (show reg ≠ g.rStopCh from hall 22)]
    exact hs1Keep reg (hall 1) (hall 2) (hall 21)
  · exact (hkeepCall 3 (by decide)).trans ((hs4Keep2 g.rH (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 3 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))))
  · exact (hkeepCall 10 (by decide)).trans ((hs4Keep2 g.rSrc (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 10 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))))
  · exact (hkeepCall 11 (by decide)).trans ((hs4Keep2 g.rTgtTk (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rTgtTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 11 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rTgtTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))))
  · exact (hkeepCall 6 (by decide)).trans ((hs4Keep2 g.rGoneH (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 6 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))))
  · exact (hkeepCall 7 (by decide)).trans ((hs4Keep2 g.rGoneT (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 7 (by decide)).symm)).trans
        ((Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans
          (hs1Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))))))

end PartC

/-! ### 5. Complete Local Chunk-Tree Deletion Repair (`repairChunkTree12`) -/

section Repair

/-- Full local deletion repair of a `ChunkTreeRep12`:
1. Locate containing chunk & 3-chunk window and delete `≤ 3` old chunks from RB-tree.
2. Retire old window tickets into `(g.rGoneH, g.rGoneT)`, build & pack spliced fragment,
   and hardware-`.release` retired + temporary rows.
3. Splice born chunks into DLL, insert born chunks into RB-tree, and emit `RecordKeys.describe`
   reports into `g.rRepH`. -/
def repairChunkTree12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  .seq g.rT0 (locateAndDeleteWindow12 g)
    (.seq g.rT0 (retireAndRebuildWindow12 g)
      (spliceInsertDescribe12 g))

private theorem map_eq_window_split {α β : Type*} (f : α → β)
    {xs : List α} {csL csR : List β} {optP optN : Option β} {cC : β}
    (h : xs.map f = csL ++ optP.toList ++ [cC] ++ optN.toList ++ csR) :
    ∃ (leftEs rightEs : List α) (prev? next? : Option α) (eC : α),
      xs = leftEs ++ (prev?.toList ++ [eC] ++ next?.toList) ++ rightEs ∧
      leftEs.map f = csL ∧ prev?.map f = optP ∧ f eC = cC ∧
      next?.map f = optN ∧ rightEs.map f = csR := by
  have h1 : xs.map f = (csL ++ optP.toList) ++ (cC :: (optN.toList ++ csR)) := by
    simpa [List.append_assoc] using h
  obtain ⟨pre, postC, rfl, hpre, hpostC⟩ := List.map_eq_append_iff.mp h1
  cases postC with
  | nil => simp at hpostC
  | cons eC post =>
    simp only [List.map_cons, List.cons.injEq] at hpostC
    obtain ⟨heC, hpost⟩ := hpostC
    obtain ⟨leftEs, pL, rfl, hL, hpL⟩ := List.map_eq_append_iff.mp hpre
    obtain ⟨nL, rightEs, rfl, hnL, hR⟩ := List.map_eq_append_iff.mp hpost
    have hp : ∃ prev? : Option α, pL = prev?.toList ∧ prev?.map f = optP := by
      cases optP with
      | none => cases pL with
        | nil => exact ⟨none, rfl, rfl⟩
        | cons _ _ => simp at hpL
      | some cp => cases pL with
        | nil => simp at hpL
        | cons ep rest =>
          cases rest with
          | nil => simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons.injEq] at hpL
                   exact ⟨some ep, rfl, by simp [hpL.1]⟩
          | cons _ _ => simp at hpL
    have hn : ∃ next? : Option α, nL = next?.toList ∧ next?.map f = optN := by
      cases optN with
      | none => cases nL with
        | nil => exact ⟨none, rfl, rfl⟩
        | cons _ _ => simp at hnL
      | some cn => cases nL with
        | nil => simp at hnL
        | cons en rest =>
          cases rest with
          | nil => simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons.injEq] at hnL
                   exact ⟨some en, rfl, by simp [hnL.1]⟩
          | cons _ _ => simp at hnL
    obtain ⟨prev?, rfl, hpm⟩ := hp
    obtain ⟨next?, rfl, hnm⟩ := hn
    exact ⟨leftEs, rightEs, prev?, next?, eC, by simp [List.append_assoc], hL, hpm, heC, hnm, hR⟩

set_option maxHeartbeats 1000000 in
theorem repairChunkTree12_runs {R : ℕ} (g : ChunkRegs R) (s : PointerMachine.Store R 12)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {ownRows callRows tickets restFrame : Rows 12} {order : List ℕ}
    {cs csL csR : List (List Point)} {optP optN : Option (List Point)} {cC : List Point}
    {p : Point} {exposed : List Point} {h : ℕ} (hpos : 0 < h)
    (hheap : s.heap = ownRows ∪ callRows ∪ (tickets ∪ restFrame))
    (hdisOC : ownRows.Disjoint callRows) (hdisOT : ownRows.Disjoint tickets)
    (hdisOF : ownRows.Disjoint restFrame) (hdisCT : callRows.Disjoint tickets)
    (hdisCF : callRows.Disjoint restFrame) (hdisTF : tickets.Disjoint restFrame)
    (hrep : ChunkTreeRep12 tkAddr tag tickets.keys (s.reg g.rRbRoot) (s.reg g.rDllH) (s.reg g.rDllT) cs ownRows)
    (hcsSplit : cs = csL ++ optP.toList ++ [cC] ++ optN.toList ++ csR)
    (hoptPNil : optP = none → csL = []) (hoptNNil : optN = none → csR = [])
    (hpIn : p ∈ cC)
    (hord : (cs.flatten.map Prod.fst).Pairwise (· < ·))
    (hordNew : ((csL.flatten ++ (optP.toList.flatten ++ Merger.splice p exposed cC ++ optN.toList.flatten) ++
      csR.flatten).map Prod.fst).Pairwise (· < ·))
    (hcl6 : Closed6 tickets.keys tickets)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hcsIn : ∀ c ∈ cs, ∀ q ∈ c, tag q ∈ lineSet)
    (hexpIn : ∀ q ∈ exposed, tag q ∈ lineSet)
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (hexpList : PointList12 tkAddr tag restFrame (s.reg g.rSrc) exposed)
    (htgt : s.reg g.rTgtTk = .ptr (tkAddr (tag p)))
    (hHreg : s.reg g.rH = .scalar (h : ℝ)) (hnil : s.reg g.rNil = .nil) :
    let retiredCs := optP.toList ++ [cC] ++ optN.toList
    let frag := optP.toList.flatten ++ Merger.splice p exposed cC ++ optN.toList.flatten
    let bornCs := packList h frag
    let cs' := csL ++ bornCs ++ csR
    ∃ t ownRows' callRows' order' goneAddrs work,
      (repairChunkTree12 g).Runs s t work
        (s.size + totalPts retiredCs + 4 * frag.length + 5 * bornCs.length + 4) ∧
      work ≤ (3 * deletionRate + 22) * (2 * Nat.log2 (cs.length + 1) + 3) +
        70 * totalPts retiredCs + 30 * exposed.length + 316 * frag.length +
        bornCs.length * (insertionRate * (2 * Nat.log2 (cs'.length + 1) + 3) + 250) + 520 ∧
      t.heap = ownRows' ∪ callRows' ∪ (tickets ∪ restFrame) ∧
      ownRows'.Disjoint callRows' ∧ ownRows'.Disjoint (tickets ∪ restFrame) ∧ callRows'.Disjoint (tickets ∪ restFrame) ∧
      ChunkTreeRep12 tkAddr tag tickets.keys (t.reg g.rRbRoot) (t.reg g.rDllH) (t.reg g.rDllT) cs' ownRows' ∧
      CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + totalPts retiredCs + 3 * (frag.length + bornCs.length) ∧
      (∀ i row, callRows.lookup i = some row → callRows'.lookup i = some row) ∧
      TkChain12 tkAddr callRows' goneAddrs (t.reg g.rGoneH) (t.reg g.rGoneT) (retiredCs.flatten.map tag) ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows' (t.reg g.rRepH)
        ((Sentinels.Symbolic.RecordKeys.describe
          (csL.flatten.getLast?.map (Row.ofPoint tag))
          (csR.flatten.head?.map (Row.ofPoint tag))
          (bornCs.map (List.map (Row.ofPoint tag)))).ret) ∧
      (∀ reg : Fin R, (∀ i : Fin 45, reg ≠ g.reg i) → t.reg reg = s.reg reg) ∧
      t.reg g.rH = .scalar (h : ℝ) ∧ t.reg g.rNil = .nil ∧
      t.reg g.rSrc = s.reg g.rSrc ∧ t.reg g.rTgtTk = s.reg g.rTgtTk := by
  intro retiredCs frag bornCs cs'
  obtain ⟨rbRows, chRows, ptRows, rbTree, es, rfl, hdisR_Ch, hdisR_Pt, hdisCh_Pt,
      hcsEq, htkEs, _, hdll, hrbReg, hrbK, hst, hsep, hen, href, hdisIds, hwf, htoL⟩ := hrep
  obtain ⟨leftEs, rightEs, prev?, next?, eC, hesEq, hLMap, hPMap, hCEq, hNMap, hRMap⟩ :=
    map_eq_window_split ChunkEntry.pts (hcsEq.symm.trans hcsSplit)
  have hprevNil : prev? = none → leftEs = [] := fun h => by
    have : csL = [] := hoptPNil (by rw [← hPMap, h]; rfl)
    rw [this] at hLMap; exact List.map_eq_nil_iff.mp hLMap
  have hnextNil : next? = none → rightEs = [] := fun h => by
    have : csR = [] := hoptNNil (by rw [← hNMap, h]; rfl)
    rw [this] at hRMap; exact List.map_eq_nil_iff.mp hRMap
  have hordEs : ((es.flatMap ChunkEntry.pts).map Prod.fst).Pairwise (· < ·) := by
    rw [List.flatMap_def, ← hcsEq]; exact hord
  have hdisR_C : rbRows.Disjoint callRows := fun i h1 h2 => hdisOC i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisCh_C : chRows.Disjoint callRows := fun i h1 h2 => hdisOC i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisPt_C : ptRows.Disjoint callRows := fun i h1 h2 => hdisOC i (Finmap.mem_union.mpr (.inr h1)) h2
  have hdisR_T : rbRows.Disjoint tickets := fun i h1 h2 => hdisOT i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisCh_T : chRows.Disjoint tickets := fun i h1 h2 => hdisOT i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisPt_T : ptRows.Disjoint tickets := fun i h1 h2 => hdisOT i (Finmap.mem_union.mpr (.inr h1)) h2
  have hdisR_F : rbRows.Disjoint restFrame := fun i h1 h2 => hdisOF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisCh_F : chRows.Disjoint restFrame := fun i h1 h2 => hdisOF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisPt_F : ptRows.Disjoint restFrame := fun i h1 h2 => hdisOF i (Finmap.mem_union.mpr (.inr h1)) h2
  have hdisR_Pay : rbRows.Disjoint (chRows ∪ ptRows ∪ tickets) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisR_Ch, hdisR_Pt⟩, hdisR_T⟩
  have hdisR_CF : rbRows.Disjoint (callRows ∪ restFrame) := rows_disjoint_union_right.mpr ⟨hdisR_C, hdisR_F⟩
  have hdisPay_CF : (chRows ∪ ptRows ∪ tickets).Disjoint (callRows ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_C, hdisPt_C⟩, rows_disjoint_comm hdisCT⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_F, hdisPt_F⟩, hdisTF⟩⟩
  have hsHeapA : s.heap = rbRows ∪ (chRows ∪ ptRows ∪ tickets) ∪ (callRows ∪ restFrame) := by
    rw [hheap]; apply Finmap.ext_lookup; intro i
    by_cases hr : i ∈ rbRows
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
    · by_cases hch : i ∈ chRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hch)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hch)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hch)), Finmap.lookup_union_right hr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hch)))))),
          Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hch)),
          Finmap.lookup_union_left hch]
      · by_cases hpt : i ∈ ptRows
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpt)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr hch),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpt)))))),
            Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
            Finmap.lookup_union_right hch]
        · have hnOwn : i ∉ rbRows ∪ chRows ∪ ptRows := fun m =>
            (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hr hch) hpt
          by_cases hc : i ∈ callRows
          · have hnt : i ∉ tickets := fun m => hdisCT i hc m
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hnOwn,
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hch hpt) hnt),
              Finmap.lookup_union_left hc]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnOwn hc)]
            by_cases ht : i ∈ tickets
            · rw [Finmap.lookup_union_left ht,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr ht)))),
                Finmap.lookup_union_right hr, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hch hpt)]
            · rw [Finmap.lookup_union_right ht,
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hch hpt) ht),
                Finmap.lookup_union_right hc]
  have hpTagIn : tag p ∈ lineSet := hcsIn cC (by rw [hcsSplit]; simp) p hpIn
  -- Part A: `locateAndDeleteWindow12`
  obtain ⟨s1, rbRows3, rbTree3, wA, chL, chRet, chR, ptL, ptRet, ptR, headL, tailL, headRet, tailRet, headR, tailR,
      stepA, hwA, hs1Sz, hs1HeapA, hdisR3_Pay, hdisR3_CF, hrbK3, hst3, hsep3, hen3, href3, hdisIds3, hwf3, htoL3,
      hs1Rb, hs1Prev, hs1Cen, hs1Next, hs1LOut, hs1ROut, hs1LTk, hs1RTk,
      hchAll, hdisL_Ret, hdisL_R, hdisRet_R, hptAll, hdisPtL_Ret, hdisPtL_R, hdisPtRet_R,
      hdllL, hdllRet, hdllR, hs1DllH, hs1DllT, hheadRetEq, hs1Keep⟩ :=
    locateAndDeleteWindow12_runs g s hesEq hprevNil hnextNil (hCEq.symm ▸ hpIn) hordEs
      hsHeapA hdisR_Pay hdisR_CF hdisPay_CF hdisCh_T hdisPt_T hdll htkEs hcl6 (htkPts p hpTagIn)
      hrbK hst hsep hen href hdisIds hwf htoL hrbReg htgt hnil
  -- Repartition `s1.heap` for Part B
  let otherFrame := rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) ∪ restFrame
  have hdisR3_Ch : rbRows3.Disjoint chRows := fun i h1 h2 => hdisR3_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))
  have hdisR3_Pt : rbRows3.Disjoint ptRows := fun i h1 h2 => hdisR3_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisR3_T : rbRows3.Disjoint tickets := fun i h1 h2 => hdisR3_Pay i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR3_C : rbRows3.Disjoint callRows := fun i h1 h2 => hdisR3_CF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR3_F : rbRows3.Disjoint restFrame := fun i h1 h2 => hdisR3_CF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisChRet_PtRet : chRet.Disjoint ptRet := fun i h1 h2 =>
    hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))
      (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisRet_C : (chRet ∪ ptRet).Disjoint callRows := rows_disjoint_union_left.mpr
    ⟨fun i h1 h2 => hdisCh_C i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2,
     fun i h1 h2 => hdisPt_C i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2⟩
  have hdisRet_T : (chRet ∪ ptRet).Disjoint tickets := rows_disjoint_union_left.mpr
    ⟨fun i h1 h2 => hdisCh_T i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2,
     fun i h1 h2 => hdisPt_T i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2⟩
  have hdisRet_O : (chRet ∪ ptRet).Disjoint otherFrame := by
    refine rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · exact rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisR3_Ch i h2 (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))),
         fun i h1 h2 => hdisR3_Pt i h2 (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))⟩
    · refine rows_disjoint_union_left.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisL_Ret, hdisRet_R⟩,
          rows_disjoint_union_right.mpr ⟨fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
            fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) (hptAll ▸ Finmap.mem_union.mpr (.inr h2))⟩⟩,
        rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))),
            fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inr h2)) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))⟩,
          rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisPtL_Ret, hdisPtRet_R⟩⟩⟩
    · exact rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisCh_F i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2,
         fun i h1 h2 => hdisPt_F i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2⟩
  have hdisC_O : callRows.Disjoint otherFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisR3_C,
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisCh_C i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) h1,
         fun i h1 h2 => hdisCh_C i (hchAll ▸ Finmap.mem_union.mpr (.inr h2)) h1⟩,
        rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisPt_C i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) h1,
         fun i h1 h2 => hdisPt_C i (hptAll ▸ Finmap.mem_union.mpr (.inr h2)) h1⟩⟩⟩, hdisCF⟩
  have hdisT_O : tickets.Disjoint otherFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisR3_T,
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisCh_T i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) h1,
         fun i h1 h2 => hdisCh_T i (hchAll ▸ Finmap.mem_union.mpr (.inr h2)) h1⟩,
        rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisPt_T i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) h1,
         fun i h1 h2 => hdisPt_T i (hptAll ▸ Finmap.mem_union.mpr (.inr h2)) h1⟩⟩⟩, hdisTF⟩
  have hs1HeapB : s1.heap = (chRet ∪ ptRet) ∪ callRows ∪ (tickets ∪ otherFrame) := by
    rw [hs1HeapA, hchAll, hptAll]
    apply Finmap.ext_lookup; intro i
    by_cases hcr : i ∈ chRet
    · have hnr : i ∉ rbRows3 := fun m => hdisR3_Ch i m (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr))))
      have hnl : i ∉ chL := fun m => hdisL_Ret i m hcr
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr)))))))))),
        Finmap.lookup_union_right hnr,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr)), Finmap.lookup_union_right hnl,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcr)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcr)), Finmap.lookup_union_left hcr]
    · by_cases hpr : i ∈ ptRet
      · have hnr : i ∉ rbRows3 := fun m => hdisR3_Pt i m (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpr))))
        have hnch : i ∉ chL ∪ chRet ∪ chR := fun m => hdisCh_Pt i (hchAll ▸ m) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpr))))
        have hnpl : i ∉ ptL := fun m => hdisPtL_Ret i m hpr
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpr)))))))))),
          Finmap.lookup_union_right hnr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpr)))))),
          Finmap.lookup_union_right hnch,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpr)), Finmap.lookup_union_right hnpl,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpr)), Finmap.lookup_union_right hcr]
      · have hnRet : i ∉ chRet ∪ ptRet := fun m => (Finmap.mem_union.mp m).elim hcr hpr
        by_cases hc : i ∈ callRows
        · have hnr : i ∉ rbRows3 := fun m => hdisR3_C i m hc
          have hnp : i ∉ (chL ∪ chRet ∪ chR) ∪ (ptL ∪ ptRet ∪ ptR) ∪ tickets := fun m => hdisPay_CF i (hchAll ▸ hptAll ▸ m) (Finmap.mem_union.mpr (.inl hc))
          rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnr hnp),
            Finmap.lookup_union_left hc,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hnRet]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnRet hc)]
          by_cases ht : i ∈ tickets
          · have hnr : i ∉ rbRows3 := fun m => hdisR3_T i m ht
            have hncp : i ∉ (chL ∪ chRet ∪ chR) ∪ (ptL ∪ ptRet ∪ ptR) := fun m =>
              (Finmap.mem_union.mp m).elim (fun m1 => hdisCh_T i (hchAll ▸ m1) ht) (fun m2 => hdisPt_T i (hptAll ▸ m2) ht)
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr ht)))),
              Finmap.lookup_union_right hnr, Finmap.lookup_union_right hncp, Finmap.lookup_union_left ht]
          · rw [Finmap.lookup_union_right ht]
            by_cases hr : i ∈ rbRows3
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
            · by_cases hcl : i ∈ chL
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))))))))),
                  Finmap.lookup_union_right hr,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcl)), Finmap.lookup_union_left hcl,
                  show otherFrame = rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) ∪ restFrame from rfl,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))))),
                  Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcl)),
                  Finmap.lookup_union_left hcl]
              · by_cases hcr2 : i ∈ chR
                · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr2)))))))),
                    Finmap.lookup_union_right hr,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr2)))),
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr2)),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcl hcr),
                    show otherFrame = rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) ∪ restFrame from rfl,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr2)))))),
                    Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr2)),
                    Finmap.lookup_union_right hcl]
                · have hnch : i ∉ chL ∪ chRet ∪ chR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hcl hcr) hcr2
                  have hnclr : i ∉ chL ∪ chR := fun m => (Finmap.mem_union.mp m).elim hcl hcr2
                  by_cases hpl : i ∈ ptL
                  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hpl)))))))))),
                      Finmap.lookup_union_right hr,
                      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hpl)))))),
                      Finmap.lookup_union_right hnch,
                      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpl)), Finmap.lookup_union_left hpl,
                      show otherFrame = rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) ∪ restFrame from rfl,
                      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hpl)))))),
                      Finmap.lookup_union_right hr, Finmap.lookup_union_right hnclr, Finmap.lookup_union_left hpl]
                  · by_cases hpr2 : i ∈ ptR
                    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr2)))))))),
                        Finmap.lookup_union_right hr,
                        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr2)))),
                        Finmap.lookup_union_right hnch, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hpl hpr),
                        show otherFrame = rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) ∪ restFrame from rfl,
                        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr2)))))),
                        Finmap.lookup_union_right hr, Finmap.lookup_union_right hnclr, Finmap.lookup_union_right hpl]
                    · have hnpt : i ∉ ptL ∪ ptRet ∪ ptR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hpl hpr) hpr2
                      have hnplr : i ∉ ptL ∪ ptR := fun m => (Finmap.mem_union.mp m).elim hpl hpr2
                      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnch hnpt) ht),
                        Finmap.lookup_union_right hc,
                        Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim hnclr hnplr)]
  have hstopRet : ∀ a, Option.elim rightEs.head? .nil (fun e => Word.ptr e.addr) = .ptr a → a ∉ chRet.keys := fun a ha hm => by
    cases rightEs with
    | nil => simp at ha
    | cons r rs =>
      simp only [List.head?_cons, Option.elim_some] at ha
      obtain rfl := Word.ptr.inj ha
      have hrInR : r.addr ∈ chR := Finmap.mem_keys.mp (hdllR.keys_eq.1.symm ▸ List.mem_toFinset.mpr (.head _))
      exact hdisRet_R r.addr (Finmap.mem_keys.mp hm) hrInR
  have hcNd : eC.pts.Nodup := by
    have heCMem : eC ∈ es := hesEq ▸ List.mem_append_left _ (List.mem_append_right _ (by simp))
    have hpwC : (eC.pts.map Prod.fst).Pairwise (· < ·) := by
      obtain ⟨L, R, rfl⟩ := List.append_of_mem heCMem
      simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.pairwise_append] at hordEs
      exact hordEs.2.1.1
    exact List.Nodup.of_map Prod.fst (hpwC.imp fun h => ne_of_lt h)
  have hexpLift : PointList12 tkAddr tag otherFrame (s1.reg g.rSrc) exposed := by
    have hs1Src : s1.reg g.rSrc = s.reg g.rSrc :=
      hs1Keep g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 10 (by decide)).symm)
    rw [hs1Src]
    refine hexpList.mono fun i r rd => ?_
    have hmF : i ∈ restFrame := Finmap.mem_of_lookup_eq_some rd
    have hnPre : i ∉ rbRows3 ∪ (chL ∪ chR ∪ (ptL ∪ ptR)) := fun m =>
      (Finmap.mem_union.mp m).elim (fun h1 => hdisR3_F i h1 hmF) fun m1 =>
        (Finmap.mem_union.mp m1).elim
          (fun m2 => (Finmap.mem_union.mp m2).elim
            (fun h2 => hdisCh_F i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) hmF)
            (fun h3 => hdisCh_F i (hchAll ▸ Finmap.mem_union.mpr (.inr h3)) hmF))
          (fun m2 => (Finmap.mem_union.mp m2).elim
            (fun h2 => hdisPt_F i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))) hmF)
            (fun h3 => hdisPt_F i (hptAll ▸ Finmap.mem_union.mpr (.inr h3)) hmF))
    rw [Finmap.lookup_union_right hnPre, rd]
  have hs1Ar : s1.reg g.rAr = s.reg g.rAr :=
    hs1Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 5 (by decide)).symm)
  have hs1Tgt : s1.reg g.rTgtTk = .ptr (tkAddr (tag p)) :=
    (hs1Keep g.rTgtTk (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 11 (by decide)).symm)).trans htgt
  have hs1H : s1.reg g.rH = .scalar (h : ℝ) :=
    (hs1Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 3 (by decide)).symm)).trans hHreg
  have hs1Nil : s1.reg g.rNil = .nil :=
    (hs1Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans hnil
  have hretIn : ∀ e ∈ prev?.toList ++ [eC] ++ next?.toList, ∀ q ∈ e.pts, tag q ∈ lineSet := fun e he q hq => by
    have heEs : e ∈ es := hesEq ▸ List.mem_append_left _ (List.mem_append_right _ he)
    exact hcsIn e.pts (hcsEq ▸ List.mem_map_of_mem heEs) q hq
  -- Part B: `retireAndRebuildWindow12`
  obtain ⟨s2, chBorn, ptBorn, bornEs, callRows1, order1, goneAddrs, wB,
      stepB, hwB, hs2HeapB, hdisBornCP, hdisBorn_C1, hdisBorn_TO, hdisC1_TO,
      hbornMapRaw, hdllBorn, hpool1, hcardC1, hpresC1, hchain1, hs2H, hs2Nil, hs2Keep⟩ :=
    retireAndRebuildWindow12_runs g s1 hpos hs1HeapB hdisChRet_PtRet hdisRet_C
      (rows_disjoint_union_right.mpr ⟨hdisRet_T, hdisRet_O⟩)
      (rows_disjoint_union_right.mpr ⟨hdisCT, hdisC_O⟩) hdisT_O
      hstopRet hdllRet (hs1Ar.symm ▸ hpool) htkPts hretIn hexpIn hcNd (hCEq.symm ▸ hpIn)
      hexpLift hs1Prev hs1Cen hs1Next hs1ROut hheadRetEq hs1Tgt hs1H hs1Nil
  -- Exact equality between `retiredEs.map pts` / `frag` and `retiredCs` / `frag`
  have hretMapEq : (prev?.toList ++ [eC] ++ next?.toList).map ChunkEntry.pts = retiredCs := by
    simp only [retiredCs, List.map_append, List.map_singleton, hCEq]
    have hp : prev?.toList.map ChunkEntry.pts = optP.toList := by cases prev? <;> simp [← hPMap]
    have hn : next?.toList.map ChunkEntry.pts = optN.toList := by cases next? <;> simp [← hNMap]
    rw [hp, hn]
  have hfragEq : (prev?.toList.flatMap ChunkEntry.pts ++ Merger.splice p exposed eC.pts ++ next?.toList.flatMap ChunkEntry.pts) = frag := by
    have hp : prev?.toList.flatMap ChunkEntry.pts = optP.toList.flatten := by cases prev? <;> simp [← hPMap]
    have hn : next?.toList.flatMap ChunkEntry.pts = optN.toList.flatten := by cases next? <;> simp [← hNMap]
    simp [frag, hp, hn, hCEq]
  have hbornMap : bornEs.map ChunkEntry.pts = bornCs := by simpa [hfragEq] using hbornMapRaw
  have hesNewMap : (leftEs ++ bornEs ++ rightEs).map ChunkEntry.pts = cs' := by
    simp [cs', List.map_append, hLMap, hbornMap, hRMap]
  -- Repartition `s2.heap` for Part C
  have hdisB_R3 : (chBorn ∪ ptBorn).Disjoint rbRows3 := fun i h1 h2 =>
    hdisBorn_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))))
  have hdisB_ChLR : (chBorn ∪ ptBorn).Disjoint (chL ∪ chR) := fun i h1 h2 =>
    hdisBorn_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))))))
  have hdisB_PtLR : (chBorn ∪ ptBorn).Disjoint (ptL ∪ ptR) := fun i h1 h2 =>
    hdisBorn_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))))))
  have hdisB_T : (chBorn ∪ ptBorn).Disjoint tickets := fun i h1 h2 => hdisBorn_TO i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisB_F : (chBorn ∪ ptBorn).Disjoint restFrame := fun i h1 h2 => hdisBorn_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisC1_R3 : callRows1.Disjoint rbRows3 := fun i h1 h2 =>
    hdisC1_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))))
  have hdisC1_ChLR : callRows1.Disjoint (chL ∪ chR) := fun i h1 h2 =>
    hdisC1_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))))))
  have hdisC1_PtLR : callRows1.Disjoint (ptL ∪ ptR) := fun i h1 h2 =>
    hdisC1_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))))))
  have hdisC1_T : callRows1.Disjoint tickets := fun i h1 h2 => hdisC1_TO i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisC1_F : callRows1.Disjoint restFrame := fun i h1 h2 => hdisC1_TO i h1 (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisL_B : chL.Disjoint chBorn := fun i h1 h2 => hdisB_ChLR i (Finmap.mem_union.mpr (.inl h2)) (Finmap.mem_union.mpr (.inl h1))
  have hdisB_R : chBorn.Disjoint chR := fun i h1 h2 => hdisB_ChLR i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inr h2))
  have hdisPtL_B : ptL.Disjoint ptBorn := fun i h1 h2 => hdisB_PtLR i (Finmap.mem_union.mpr (.inr h2)) (Finmap.mem_union.mpr (.inl h1))
  have hdisPtB_R : ptBorn.Disjoint ptR := fun i h1 h2 => hdisB_PtLR i (Finmap.mem_union.mpr (.inr h1)) (Finmap.mem_union.mpr (.inr h2))
  have hdisChNew_Rest : (chL ∪ chBorn ∪ chR).Disjoint (rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) ∪ callRows1 ∪ (tickets ∪ restFrame)) := by
    have hL_Pt : chL.Disjoint (ptL ∪ ptBorn ∪ ptR) :=
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
         fun i h1 h2 => hdisB_ChLR i (Finmap.mem_union.mpr (.inr h2)) (Finmap.mem_union.mpr (.inl h1))⟩,
        fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) (hptAll ▸ Finmap.mem_union.mpr (.inr h2))⟩
    have hB_Pt : chBorn.Disjoint (ptL ∪ ptBorn ∪ ptR) :=
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisB_PtLR i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inl h2)), hdisBornCP⟩,
        fun i h1 h2 => hdisB_PtLR i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inr h2))⟩
    have hR_Pt : chR.Disjoint (ptL ∪ ptBorn ∪ ptR) :=
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inr h1)) (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
         fun i h1 h2 => hdisB_ChLR i (Finmap.mem_union.mpr (.inr h2)) (Finmap.mem_union.mpr (.inr h1))⟩,
        fun i h1 h2 => hdisCh_Pt i (hchAll ▸ Finmap.mem_union.mpr (.inr h1)) (hptAll ▸ Finmap.mem_union.mpr (.inr h2))⟩
    refine rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisR3_Ch i h2 (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
         fun i h1 h2 => hdisB_R3 i (Finmap.mem_union.mpr (.inl h1)) h2⟩,
        fun i h1 h2 => hdisR3_Ch i h2 (hchAll ▸ Finmap.mem_union.mpr (.inr h1))⟩
    · exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hL_Pt, hB_Pt⟩, hR_Pt⟩
    · exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisC1_ChLR i h2 (Finmap.mem_union.mpr (.inl h1)),
         fun i h1 h2 => hdisBorn_C1 i (Finmap.mem_union.mpr (.inl h1)) h2⟩,
        fun i h1 h2 => hdisC1_ChLR i h2 (Finmap.mem_union.mpr (.inr h1))⟩
    · exact rows_disjoint_union_right.mpr
        ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
          ⟨fun i h1 h2 => hdisCh_T i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
           fun i h1 h2 => hdisB_T i (Finmap.mem_union.mpr (.inl h1)) h2⟩,
          fun i h1 h2 => hdisCh_T i (hchAll ▸ Finmap.mem_union.mpr (.inr h1)) h2⟩,
         rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
          ⟨fun i h1 h2 => hdisCh_F i (hchAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
           fun i h1 h2 => hdisB_F i (Finmap.mem_union.mpr (.inl h1)) h2⟩,
          fun i h1 h2 => hdisCh_F i (hchAll ▸ Finmap.mem_union.mpr (.inr h1)) h2⟩⟩
  have hdisR3_PtNew : rbRows3.Disjoint (ptL ∪ ptBorn ∪ ptR) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
      ⟨fun i h1 h2 => hdisR3_Pt i h1 (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
       fun i h1 h2 => hdisB_R3 i (Finmap.mem_union.mpr (.inr h2)) h1⟩,
      fun i h1 h2 => hdisR3_Pt i h1 (hptAll ▸ Finmap.mem_union.mpr (.inr h2))⟩
  have hdisPtNew_C1 : (ptL ∪ ptBorn ∪ ptR).Disjoint callRows1 :=
    rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
      ⟨fun i h1 h2 => hdisC1_PtLR i h2 (Finmap.mem_union.mpr (.inl h1)),
       fun i h1 h2 => hdisBorn_C1 i (Finmap.mem_union.mpr (.inr h1)) h2⟩,
      fun i h1 h2 => hdisC1_PtLR i h2 (Finmap.mem_union.mpr (.inr h1))⟩
  have hdisPtNew_TF : (ptL ∪ ptBorn ∪ ptR).Disjoint (tickets ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisPt_T i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
         fun i h1 h2 => hdisB_T i (Finmap.mem_union.mpr (.inr h1)) h2⟩,
        fun i h1 h2 => hdisPt_T i (hptAll ▸ Finmap.mem_union.mpr (.inr h1)) h2⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisPt_F i (hptAll ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
         fun i h1 h2 => hdisB_F i (Finmap.mem_union.mpr (.inr h1)) h2⟩,
        fun i h1 h2 => hdisPt_F i (hptAll ▸ Finmap.mem_union.mpr (.inr h1)) h2⟩⟩
  have hs2HeapC : s2.heap = (chL ∪ chBorn ∪ chR) ∪ (rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) ∪ callRows1 ∪ (tickets ∪ restFrame)) := by
    rw [hs2HeapB]; apply Finmap.ext_lookup; intro i
    by_cases hcb : i ∈ chBorn
    · have hnl : i ∉ chL := fun m => hdisL_B i m hcb
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcb)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcb)), Finmap.lookup_union_left hcb,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcb)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcb)), Finmap.lookup_union_right hnl]
    · by_cases hpb : i ∈ ptBorn
      · have hnch : i ∉ chL ∪ chBorn ∪ chR := fun m => hdisChNew_Rest i m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb))))))))))
        have hnr : i ∉ rbRows3 := fun m => hdisB_R3 i (Finmap.mem_union.mpr (.inr hpb)) m
        have hnpl : i ∉ ptL := fun m => hdisPtL_B i m hpb
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpb)), Finmap.lookup_union_right hcb,
          Finmap.lookup_union_right hnch,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpb)))))),
          Finmap.lookup_union_right hnr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpb)),
          Finmap.lookup_union_right hnpl]
      · have hnB : i ∉ chBorn ∪ ptBorn := fun m => (Finmap.mem_union.mp m).elim hcb hpb
        by_cases hc : i ∈ callRows1
        · have hnch : i ∉ chL ∪ chBorn ∪ chR := fun m => hdisChNew_Rest i m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc))))
          have hnrp : i ∉ rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) := fun m => (Finmap.mem_union.mp m).elim (fun h1 => hdisC1_R3 i hc h1) (fun h2 => hdisPtNew_C1 i h2 hc)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hnB,
            Finmap.lookup_union_right hnch,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hnrp]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnB hc)]
          by_cases ht : i ∈ tickets
          · have hnch : i ∉ chL ∪ chBorn ∪ chR := fun m => hdisChNew_Rest i m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ht))))
            have hnrpc : i ∉ rbRows3 ∪ (ptL ∪ ptBorn ∪ ptR) ∪ callRows1 := fun m =>
              (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim (fun h1 => hdisR3_T i h1 ht) (fun h2 => hdisPtNew_TF i h2 (Finmap.mem_union.mpr (.inl ht)))) (fun h3 => hdisC1_T i h3 ht)
            rw [Finmap.lookup_union_left ht, Finmap.lookup_union_right hnch,
              Finmap.lookup_union_right hnrpc, Finmap.lookup_union_left ht]
          · rw [Finmap.lookup_union_right ht]
            by_cases hr : i ∈ rbRows3
            · have hnch : i ∉ chL ∪ chBorn ∪ chR := fun m => hdisChNew_Rest i m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr))))))
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr,
                Finmap.lookup_union_right hnch,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
            · by_cases hcl : i ∈ chL
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))))),
                  Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcl)),
                  Finmap.lookup_union_left hcl,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcl)))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcl)), Finmap.lookup_union_left hcl]
              · by_cases hcr : i ∈ chR
                · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcr)))))),
                    Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr)),
                    Finmap.lookup_union_right hcl,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr)),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcl hcb)]
                · have hnch : i ∉ chL ∪ chBorn ∪ chR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hcl hcb) hcr
                  have hnclr : i ∉ chL ∪ chR := fun m => (Finmap.mem_union.mp m).elim hcl hcr
                  rw [Finmap.lookup_union_right hnch]
                  by_cases hpl : i ∈ ptL
                  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hpl)))))),
                      Finmap.lookup_union_right hr, Finmap.lookup_union_right hnclr, Finmap.lookup_union_left hpl,
                      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hpl)))))))),
                      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hpl)))))),
                      Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpl)),
                      Finmap.lookup_union_left hpl]
                  · by_cases hpr : i ∈ ptR
                    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr)))))),
                        Finmap.lookup_union_right hr, Finmap.lookup_union_right hnclr, Finmap.lookup_union_right hpl,
                        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr)))))),
                        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr)))),
                        Finmap.lookup_union_right hr, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hpl hpb)]
                    · have hnplr : i ∉ ptL ∪ ptR := fun m => (Finmap.mem_union.mp m).elim hpl hpr
                      have hnpt : i ∉ ptL ∪ ptBorn ∪ ptR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hpl hpb) hpr
                      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim hnclr hnplr),
                        Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hr hnpt) hc),
                        Finmap.lookup_union_right ht]
  have hflatNew : (leftEs ++ bornEs ++ rightEs).flatMap ChunkEntry.pts = csL.flatten ++ frag ++ csR.flatten := by
    rw [List.flatMap_def, hesNewMap, List.flatten_append, List.flatten_append, (packList_spec h hpos frag).1]
  have hpwNew : ((leftEs ++ bornEs ++ rightEs).map ChunkEntry.key).Pairwise (· < ·) :=
    (pairwise_x_chunks (hflatNew.symm ▸ hordNew)).1
  have hfragIn : ∀ q ∈ frag, tag q ∈ lineSet := fun q hq => by
    have hq1 : q ∈ optP.toList.flatten ∨ q ∈ Merger.splice p exposed cC ∨ q ∈ optN.toList.flatten := by
      simpa [frag, List.mem_append, or_assoc] using hq
    rcases hq1 with h1 | h2 | h3
    · obtain ⟨c, hc, hqc⟩ := List.mem_flatten.mp h1
      exact hcsIn c (by rw [hcsSplit]; simp [hc]) q hqc
    · have hsp : q ∈ exposed ∨ q ∈ cC := by
        clear * - h2; induction cC with
        | nil => simp [Merger.splice] at h2
        | cons x xs ih =>
          by_cases hx : x = p
          · simp only [Merger.splice, hx, ite_true, List.mem_append] at h2
            rcases h2 with h1 | h3
            · exact .inl h1
            · exact .inr (.tail _ h3)
          · simp only [Merger.splice, hx, ite_false, List.mem_cons] at h2
            rcases h2 with rfl | h3
            · exact .inr (.head _)
            · rcases ih h3 with h4 | h5
              · exact .inl h4
              · exact .inr (.tail _ h5)
      exact hsp.elim (hexpIn q) (hcsIn cC (by rw [hcsSplit]; simp) q)
    · obtain ⟨c, hc, hqc⟩ := List.mem_flatten.mp h3
      exact hcsIn c (by rw [hcsSplit]; simp [hc]) q hqc
  have hbornIn : ∀ e ∈ bornEs, ∀ q ∈ e.pts, tag q ∈ lineSet := fun e he q hq => by
    have hqf : q ∈ frag := by
      rw [← (packList_spec h hpos frag).1, ← (show bornEs.map ChunkEntry.pts = packList h frag from hbornMap), ← List.flatMap_def]
      exact List.mem_flatMap.mpr ⟨e, he, hq⟩
    exact hfragIn q hqf
  have htkNew : ∀ e ∈ leftEs ++ bornEs ++ rightEs, ∀ q ∈ e.pts, tkAddr (tag q) ∈ tickets.keys := fun e he q hq => by
    have hqIn : tag q ∈ lineSet := by
      simp only [List.mem_append] at he
      rcases he with (hL | hB) | hR
      · exact hcsIn e.pts (by rw [hcsSplit]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hLMap ▸ List.mem_map_of_mem hL))))) q hq
      · exact hbornIn e hB q hq
      · exact hcsIn e.pts (by rw [hcsSplit]; exact List.mem_append_right _ (hRMap ▸ List.mem_map_of_mem hR)) q hq
    obtain ⟨_, rdT, _⟩ := htkPts q hqIn
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT)
  have hleftPtIn : ∀ q ∈ leftEs.getLast?.map ChunkEntry.last, tag q ∈ lineSet := fun q hq => by
    rw [← chunkEntries_flatMap_last, List.flatMap_def, hLMap] at hq
    obtain ⟨c, hc, hqc⟩ := List.mem_flatten.mp (List.mem_of_mem_getLast? hq)
    exact hcsIn c (by rw [hcsSplit]; simp [hc]) q hqc
  have hrightPtIn : ∀ q ∈ rightEs.head?.map ChunkEntry.first, tag q ∈ lineSet := fun q hq => by
    rw [← chunkEntries_flatMap_head, List.flatMap_def, hRMap] at hq
    obtain ⟨c, hc, hqc⟩ := List.mem_flatten.mp (List.mem_of_mem_head? hq)
    exact hcsIn c (by rw [hcsSplit]; simp [hc]) q hqc
  have hs2KeepC : ∀ j : Fin 45, j ∈ ([0, 1, 2, 10, 11, 15, 16, 24, 25] : List (Fin 45)) → s2.reg (g.reg j) = s1.reg (g.reg j) := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    apply hs2Keep
    all_goals first | apply g.ne; omega | intro i; exact (g.rbBank_ne_of_lt26 i j (by omega)).symm
  -- Part C: `spliceInsertDescribe12`
  obtain ⟨s3, ownRows', callRows', order', wC, stepC, hwC, hs3Heap, hdisOC', hdisOTF', hdisCTF',
      htreeRep', hpool', hcardC', hpresC', hreps', hs3Nil, hs3KeepOut, hs3H, hs3Src, hs3Tgt, hs3GoneH, hs3GoneT⟩ :=
    spliceInsertDescribe12_runs g s2 (esOld := es) hs2HeapC
      hdisL_B hdisL_R hdisB_R hdisPtL_B hdisPtL_R hdisPtB_R hdisChNew_Rest
      hdisR3_PtNew (rows_disjoint_comm hdisC1_R3) (rows_disjoint_union_right.mpr ⟨hdisR3_T, hdisR3_F⟩)
      hdisPtNew_C1 hdisPtNew_TF (rows_disjoint_union_right.mpr ⟨hdisC1_T, hdisC1_F⟩) hdisTF
      hdllL hdllBorn hdllR hdll.keys_eq.2.1
      (fun e he => by
        rw [hesEq]; rcases List.mem_append.mp he with hL | hR
        · exact List.mem_append_left _ (List.mem_append_left _ hL)
        · exact List.mem_append_right _ hR)
      hpwNew htkNew hcl6 htkPts hbornIn hleftPtIn hrightPtIn
      hrbK3 hst3 hsep3 hen3 href3 hdisIds3 hwf3 htoL3 hpool1
      ((hs2KeepC 0 (by decide)).trans hs1Rb)
      ((hs2KeepC 15 (by decide)).trans hs1LOut)
      ((hs2KeepC 16 (by decide)).trans hs1ROut)
      ((hs2KeepC 24 (by decide)).trans hs1LTk)
      ((hs2KeepC 25 (by decide)).trans hs1RTk)
      (fun hneL => (hs2KeepC 1 (by decide)).trans (hs1DllH hneL))
      (fun hneR => (hs2KeepC 2 (by decide)).trans (hs1DllT hneR))
      hs2Nil
  have hfull : (repairChunkTree12 g).Runs s s3 _ _ :=
    Routine.seq_runs g.rT0 stepA (Routine.seq_runs g.rT0 stepB stepC)
  -- Final size, work, and invariant cleanups
  have hbornTot : totalPts (bornEs.map ChunkEntry.pts) = frag.length := by
    rw [hbornMap]; dsimp only [bornCs]; unfold totalPts; rw [← List.length_flatten, (packList_spec h hpos frag).1]
  have hbornLen : bornEs.length = bornCs.length := by rw [← hbornMap, List.length_map]
  have hcsLen : es.length = cs.length := by rw [hcsEq, List.length_map]
  have hcs'Len : (leftEs ++ bornEs ++ rightEs).length = cs'.length := by rw [← hesNewMap, List.length_map]
  have hs2Sz : s2.size ≤ s.size + frag.length + bornCs.length := by
    have hdisB_C1TO : (chBorn ∪ ptBorn).Disjoint (callRows1 ∪ (tickets ∪ otherFrame)) :=
      rows_disjoint_union_right.mpr ⟨hdisBorn_C1, hdisBorn_TO⟩
    have hdisRet_CTO : (chRet ∪ ptRet).Disjoint (callRows ∪ (tickets ∪ otherFrame)) :=
      rows_disjoint_union_right.mpr ⟨hdisRet_C, rows_disjoint_union_right.mpr ⟨hdisRet_T, hdisRet_O⟩⟩
    have hdisC_TO : callRows.Disjoint (tickets ∪ otherFrame) := rows_disjoint_union_right.mpr ⟨hdisCT, hdisC_O⟩
    have hszB : (chBorn ∪ ptBorn).keys.card = bornEs.length + frag.length := by
      rw [rows_union_card hdisBornCP, hdllBorn.ch_card, hdllBorn.keys_eq.2.2, hbornTot]
    have hszRet : (chRet ∪ ptRet).keys.card = (prev?.toList ++ [eC] ++ next?.toList).length + totalPts retiredCs := by
      rw [rows_union_card hdisChRet_PtRet, hdllRet.ch_card, hdllRet.keys_eq.2.2, hretMapEq]
    unfold PointerMachine.Store.size at hs1Sz ⊢
    rw [hs2HeapB, rows_union_assoc (chBorn ∪ ptBorn) callRows1 (tickets ∪ otherFrame),
      rows_union_card hdisB_C1TO, rows_union_card hdisC1_TO, hszB, hcardC1, hretMapEq]
    rw [hs1HeapB, rows_union_assoc (chRet ∪ ptRet) callRows (tickets ∪ otherFrame),
      rows_union_card hdisRet_CTO, rows_union_card hdisC_TO, hszRet] at hs1Sz
    rw [hbornLen] at hszB
    omega
  have hleftLastEq : leftEs.getLast?.map ChunkEntry.last = csL.flatten.getLast? := by
    rw [← chunkEntries_flatMap_last, List.flatMap_def, hLMap]
  have hrightHeadEq : rightEs.head?.map ChunkEntry.first = csR.flatten.head? := by
    rw [← chunkEntries_flatMap_head, List.flatMap_def, hRMap]
  refine ⟨s3, ownRows', callRows', order', goneAddrs, _,
    hfull.mono le_rfl (by
      rw [hretMapEq, hfragEq]
      rw [hbornTot, hbornLen]
      simp only [max_le_iff]
      omega),
    by
      rw [hcsLen] at hwA; rw [hretMapEq, hfragEq] at hwB; rw [hbornTot, hbornLen, hcs'Len] at hwC
      omega,
    hs3Heap, hdisOC', hdisOTF', hdisCTF',
    hesNewMap ▸ htreeRep', hpool',
    by rw [hcardC', hcardC1, hbornTot, hbornMap, hretMapEq],
    fun i row rd => hpresC' i row (hpresC1 i row rd),
    hs3GoneH.symm ▸ hs3GoneT.symm ▸ (hretMapEq ▸ hchain1).mono hpresC',
    by simpa [hleftLastEq, hrightHeadEq, hbornMap] using hreps',
    fun reg hall =>
      (hs3KeepOut reg hall).trans
        ((hs2Keep reg (hall 3) (hall 4) (hall 5) (hall 6) (hall 7) (hall 17) (hall 18) (hall 19)
            (hall 20) (hall 21) (hall 22) (hall 43) (hall 44) (fun i => hall ⟨26 + i.val, by omega⟩)).trans
          (hs1Keep reg (hall 0) (hall 12) (hall 13) (hall 14) (hall 15) (hall 16) (hall 21) (hall 23)
            (hall 24) (hall 25) (hall 43) (hall 44) (fun i => hall ⟨26 + i.val, by omega⟩))),
    hs3H.trans hs2H, hs3Nil,
    hs3Src.trans ((hs2KeepC 10 (by decide)).trans
      (hs1Keep g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 10 (by decide)).symm))),
    hs3Tgt.trans ((hs2KeepC 11 (by decide)).trans (hs1Tgt.trans htgt.symm))⟩

end Repair

end DCH.Unified.Bootstrap.PrimaryChunkTree
