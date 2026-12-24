module

public import DCH.Unified.Bootstrap.PolyPageOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyPageEdit

open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree.Sentinels.Symbolic RecordKeys
open DCH.Unified.Bootstrap.PolyPage DCH.Unified.Bootstrap.PolyPageOps
open scoped Classical

/-- Item cells borrow their endpoint keys (`KeyOwned12 tickets`) and own their field-10 list links. -/
inductive ItemList12 {α : Type*} (childAddr : α → ℕ) (tickets h : Rows 12) :
    List (RecordKeys.Item α) → Word → List ℕ → Prop
  | nil : ItemList12 childAddr tickets h [] .nil []
  | cons {e xs cell next addrs loAddr hiAddr} (row : Fin 12 → Word)
      (lookup : h.lookup cell = some row)
      (data : row 0 = .ptr (childAddr e.data))
      (lo : row 1 = .ptr loAddr) (hi : row 2 = .ptr hiAddr)
      (link : row 10 = next)
      (low : KeyOwned12 tickets h loAddr e.lo) (high : KeyOwned12 tickets h hiAddr e.hi)
      (fresh : cell ∉ addrs)
      (tail : ItemList12 childAddr tickets h xs next addrs) :
      ItemList12 childAddr tickets h (e :: xs) (.ptr cell) (cell :: addrs)

theorem ItemList12.length {α} {childAddr : α → ℕ} {tickets h xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs) : addrs.length = xs.length := by
  induction hl with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simpa using congrArg Nat.succ ih

theorem ItemList12.nodup {α} {childAddr : α → ℕ} {tickets h xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs) : addrs.Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | cons _ _ _ _ _ _ _ _ _ _ ih => exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem ItemList12.head {α} {childAddr : α → ℕ} {tickets h xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs) : w = Arena.front addrs .nil := by
  cases hl <;> rfl

theorem ItemList12.spine {α} {childAddr : α → ℕ} {tickets h xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs) : Arena.SpineAt (F := 10) 10 h addrs := by
  induction hl with
  | nil => trivial
  | cons row lookup _ _ _ link _ _ _ tail ih =>
      exact ⟨⟨row, lookup, link.trans tail.head⟩, ih⟩

theorem collect_eq_pageItems {α} (p : RecordKeys.Page α) (xs : List (RecordKeys.Item α)) :
    (RecordKeys.Page.collect p xs).ret = pageItems p ++ xs := by
  induction p generalizing xs with
  | tip => rfl
  | fork _ _ _ _ _ _ il ir => simp [RecordKeys.Page.collect, pageItems, il, ir, List.append_assoc]

def collectPop : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.freeReg (pReg 1))
    ((ops [.assignment (.copy (pReg 4) (pReg 1))]).code (pReg 17))

def collectEmit : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 9))
    ((ops [.write (pReg 9) 0 (pReg 6), .write (pReg 9) 1 (pReg 7),
      .write (pReg 9) 2 (pReg 8), .write (pReg 9) 10 (pReg 2),
      .assignment (.copy (pReg 9) (pReg 2))]).code (pReg 17))

def collectPushLeft : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 7))
    ((ops [.write (pReg 7) 0 (pReg 6), .write (pReg 7) 1 (pReg 1),
      .assignment (.copy (pReg 7) (pReg 1))]).code (pReg 17))

def collectPushRight : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 8))
    ((ops [.write (pReg 8) 0 (pReg 5), .write (pReg 8) 1 (pReg 1),
      .assignment (.copy (pReg 8) (pReg 1))]).code (pReg 17))

def collectTipBranch : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 3) 2 (pReg 6), .read (pReg 3) 4 (pReg 7),
    .read (pReg 3) 5 (pReg 8)]).code (pReg 17)) collectEmit

def collectForkBranch : Routine PageRegs 12 :=
  .seq (pReg 17) ((Script.atom (.read (pReg 3) 2 (pReg 6)) : Script PageRegs 12).code (pReg 17))
    (.seq (pReg 17) collectPushLeft collectPushRight)

def collectVisit : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 1) 0 (pReg 3), .read (pReg 1) 1 (pReg 4)]).code (pReg 17))
  (.seq (pReg 17) collectPop
    (.seq (pReg 17) ((assign (.copy (pReg 4) (pReg 1))).code (pReg 17))
      (.seq (pReg 17) ((Script.atom (.read (pReg 3) 3 (pReg 5)) : Script PageRegs 12).code (pReg 17))
        (.branch (.equal (pReg 5) (pReg 19)) collectTipBranch collectForkBranch))))

def collectFlag : Routine PageRegs 12 :=
  .branch (.equal (pReg 1) (pReg 19))
    ((assign (.constant 1 (pReg 14))).code (pReg 17))
    ((assign (.clear (pReg 14))).code (pReg 17))

def collectStep : Routine PageRegs 12 :=
  .seq (pReg 17) collectVisit collectFlag

def collectWork {α : Type*} (p : RecordKeys.Page α) : ℕ := 60 * pageDirUnits p + 30

def collectPage12 : Routine PageRegs 12 :=
  let init : Routine PageRegs 12 :=
    .seq (pReg 17) (Barrier.allocReg (pReg 6))
      ((ops [.write (pReg 6) 0 (pReg 0), .write (pReg 6) 1 (pReg 19),
        .assignment (.copy (pReg 6) (pReg 1)), .assignment (.clear (pReg 14))]).code (pReg 17))
  .seq (pReg 17) ((assign (.clear (pReg 2))).code (pReg 17))
    (.seq (pReg 17) init
      (.seq (pReg 17)
        (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) collectStep)
        ((assign (.copy (pReg 2) (pReg 0))).code (pReg 17))))

private theorem rows_mem_of_mem_erase {F : ℕ} {h : Rows F} {a k : ℕ} (m : k ∈ h.erase a) : k ∈ h :=
  (Finmap.mem_erase.mp m).2

private theorem rows_mem_insert_self {F : ℕ} (h : Rows F) (a : ℕ) (r : Fin F → Word) : a ∈ h.insert a r :=
  Finmap.mem_insert.mpr (.inl rfl)

private theorem rows_keys_insert_eq {F : ℕ} (h : Rows F) (a : ℕ) (r : Fin F → Word) :
    (h.insert a r).keys = insert a h.keys := by
  ext k; simp [Finmap.mem_keys]

private theorem lookup_union_left {F : ℕ} {a b : Rows F} {k : ℕ} {v : Fin F → Word}
    (h : a.lookup k = some v) : (a ∪ b).lookup k = some v := by
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h), h]

private theorem lookup_union_right {F : ℕ} {a b : Rows F} {k : ℕ} {v : Fin F → Word}
    (hdis : a.Disjoint b) (h : b.lookup k = some v) : (a ∪ b).lookup k = some v := by
  have hk : k ∈ b := Finmap.mem_of_lookup_eq_some h
  have hnot : k ∉ a := fun ha => hdis k ha hk
  rw [Finmap.lookup_union_right hnot, h]

private theorem rows_union_card {F : ℕ} {a b : Rows F} (hdis : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  have hd : Disjoint a.keys b.keys := by
    rw [Finset.disjoint_left]
    intro k ha hb
    exact hdis k (Finmap.mem_keys.mp ha) (Finmap.mem_keys.mp hb)
  rw [Finmap.keys_union, Finset.card_union_of_disjoint hd]

private theorem ItemList12.mono {α} {childAddr : α → ℕ} {tickets h h' : Rows 12} {xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs)
    (hsub : ∀ i r, h.lookup i = some r → h'.lookup i = some r) :
    ItemList12 childAddr tickets h' xs w addrs := by
  induction hl with
  | nil => exact .nil
  | cons row lk d lo hi lnk hlo hhi hfr _ ih =>
    obtain ⟨rLo, hloLk, hloRest⟩ := hlo
    obtain ⟨rHi, hhiLk, hhiRest⟩ := hhi
    exact .cons row (hsub _ _ lk) d lo hi lnk ⟨rLo, hsub _ _ hloLk, hloRest⟩
      ⟨rHi, hsub _ _ hhiLk, hhiRest⟩ hfr ih

private theorem ItemList12.of_itemRows_union {α} {childAddr : α → ℕ}
    {tickets itemRows pgFrame : Rows 12} {xs w addrs}
    (hl : ItemList12 childAddr tickets (itemRows ∪ pgFrame) xs w addrs)
    (hkeys : itemRows.keys = addrs.toFinset) :
    Arena.SpineAt (F := 10) 10 itemRows addrs := by
  have aux : ∀ {ys w' as_}, ItemList12 childAddr tickets (itemRows ∪ pgFrame) ys w' as_ →
      (∀ a ∈ as_, a ∈ itemRows) → Arena.SpineAt (F := 10) 10 itemRows as_ := by
    intro ys w' as_ h
    induction h with
    | nil => intro _; trivial
    | @cons e ys cell next rest loA hiA row lk _ _ _ lnk _ _ _ tail ih =>
      intro hmem
      have hc : cell ∈ itemRows := hmem cell List.mem_cons_self
      rw [Finmap.lookup_union_left hc] at lk
      exact ⟨⟨row, lk, lnk.trans tail.head⟩, ih (fun a ha => hmem a (List.mem_cons_of_mem _ ha))⟩
  exact aux hl (fun a ha => Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr ha))

private inductive CollectStack12 {α : Type*} (childAddr : α → ℕ) (tickets pg : Rows 12) :
    Rows 12 → List (RecordKeys.Page α × ℕ × Finset ℕ) → Word → List ℕ → Prop
  | nil {stkRows} : CollectStack12 childAddr tickets pg stkRows [] .nil []
  | cons {stkRows q nd qSet ws cell next rest} (row : Fin 12 → Word)
      (hlk : stkRows.lookup cell = some row)
      (h0 : row 0 = .ptr nd)
      (h1 : row 1 = next)
      (ht : PageTree childAddr tickets pg q nd qSet)
      (hfr : cell ∉ rest)
      (htail : CollectStack12 childAddr tickets pg (stkRows.erase cell) ws next rest) :
      CollectStack12 childAddr tickets pg stkRows ((q, nd, qSet) :: ws) (.ptr cell) (cell :: rest)

private theorem CollectStack12.head {α} {childAddr : α → ℕ} {tickets pg stkRows ws w as_}
    (hs : CollectStack12 childAddr tickets pg stkRows ws w as_) :
    w = Arena.front as_ .nil := by
  cases hs <;> rfl

private theorem CollectStack12.mono_insert {α} {childAddr : α → ℕ} {tickets pg stkRows ws w as_}
    (hs : CollectStack12 childAddr tickets pg stkRows ws w as_)
    {g : ℕ} (hg : g ∉ stkRows) (r : Fin 12 → Word) :
    CollectStack12 childAddr tickets pg (stkRows.insert g r) ws w as_ := by
  induction hs with
  | nil => exact .nil
  | @cons stkRows q nd qSet ws cell next rest row hlk h0 h1 ht hfr _ ih =>
    have hne : cell ≠ g := fun h => hg (h ▸ Finmap.mem_of_lookup_eq_some hlk)
    have hlk' : (stkRows.insert g r).lookup cell = some row := by
      rw [Finmap.lookup_insert_of_ne _ hne]; exact hlk
    have herase : (stkRows.insert g r).erase cell = (stkRows.erase cell).insert g r := by
      apply Finmap.ext_lookup; intro k
      by_cases hk : k = cell
      · subst hk; rw [Finmap.lookup_erase, Finmap.lookup_insert_of_ne _ hne, Finmap.lookup_erase]
      · by_cases hkg : k = g
        · subst hkg; rw [Finmap.lookup_erase_ne hk, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_erase_ne hk, Finmap.lookup_insert_of_ne _ hkg,
            Finmap.lookup_insert_of_ne _ hkg, Finmap.lookup_erase_ne hk]
    have hg' : g ∉ stkRows.erase cell := fun m => hg (rows_mem_of_mem_erase m)
    exact .cons row hlk' h0 h1 ht hfr (herase ▸ ih hg')

private def emitItems {α : Type*} :
    List (RecordKeys.Page α × ℕ × Finset ℕ) → List (RecordKeys.Item α) → List (RecordKeys.Item α)
  | [], acc => acc
  | (q, _, _) :: qs, acc => emitItems qs (pageItems q ++ acc)

private def workUnits {α : Type*} (ws : List (RecordKeys.Page α × ℕ × Finset ℕ)) : ℕ :=
  (ws.map (fun w => pageDirUnits w.1)).sum

private def stackFlag {α : Type*} (ws : List (RecordKeys.Page α × ℕ × Finset ℕ)) : Word :=
  match ws with
  | [] => .scalar 1
  | _ :: _ => .nil

private theorem collectStep_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg frame stkRows itemRows : Rows 12}
    {q : RecordKeys.Page α} {nd : ℕ} {qSet : Finset ℕ}
    {ws : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {stkW itemW : Word} {stkCell : ℕ} {stkRest itemAddrs : List ℕ}
    {acc : List (RecordKeys.Item α)}
    (s : Store PageRegs 12)
    (hheap : s.heap = stkRows ∪ (itemRows ∪ (pg ∪ frame)))
    (hdisSI : stkRows.Disjoint itemRows) (hdisSP : stkRows.Disjoint pg)
    (hdisSF : stkRows.Disjoint frame) (hdisIP : itemRows.Disjoint pg)
    (hdisIF : itemRows.Disjoint frame) (_hdisPF : pg.Disjoint frame)
    (hstkKeys : stkRows.keys = (stkCell :: stkRest).toFinset)
    (hitemKeys : itemRows.keys = itemAddrs.toFinset)
    (htk : ∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r)
    (hstk : CollectStack12 childAddr tickets pg stkRows ((q, nd, qSet) :: ws) stkW (stkCell :: stkRest))
    (hitems : ItemList12 childAddr tickets (itemRows ∪ (pg ∪ frame)) acc itemW itemAddrs)
    (r1 : s.reg (pReg 1) = stkW) (r2 : s.reg (pReg 2) = itemW)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ t stkRows' itemRows' ws' stkW' itemW' stkAddrs' itemAddrs' acc',
      collectStep.Runs s t 45 (s.size + 1) ∧
      t.size ≤ s.size + (match q with | .tip _ => 0 | .fork .. => 1) ∧
      workUnits ws' + (match q with | .tip _ => 4 | .fork .. => 6) = workUnits ((q, nd, qSet) :: ws) ∧
      emitItems ws' acc' = emitItems ((q, nd, qSet) :: ws) acc ∧
      t.heap = stkRows' ∪ (itemRows' ∪ (pg ∪ frame)) ∧
      stkRows'.Disjoint itemRows' ∧ stkRows'.Disjoint pg ∧ stkRows'.Disjoint frame ∧
      itemRows'.Disjoint pg ∧ itemRows'.Disjoint frame ∧
      stkRows'.keys = stkAddrs'.toFinset ∧ itemRows'.keys = itemAddrs'.toFinset ∧
      CollectStack12 childAddr tickets pg stkRows' ws' stkW' stkAddrs' ∧
      ItemList12 childAddr tickets (itemRows' ∪ (pg ∪ frame)) acc' itemW' itemAddrs' ∧
      t.reg (pReg 1) = stkW' ∧ t.reg (pReg 2) = itemW' ∧
      t.reg (pReg 14) = stackFlag ws' ∧ t.reg (pReg 19) = .nil := by
  cases hstk with
  | @cons _ _ _ _ _ _ next _ sRow hlkS hs0 hs1 htree hfrS htailS =>
    have hstkIn : stkCell ∈ stkRows := Finmap.mem_of_lookup_eq_some hlkS
    have hdisS_rest : stkRows.Disjoint (itemRows ∪ (pg ∪ frame)) :=
      fun k ha hb => by
        rw [Finmap.mem_union] at hb
        rcases hb with hi | hpf
        · exact hdisSI k ha hi
        · rw [Finmap.mem_union] at hpf
          exact hpf.elim (hdisSP k ha) (hdisSF k ha)
    have hlkS_full : s.heap.lookup stkCell = some sRow := by
      rw [hheap]; exact lookup_union_left hlkS
    -- Step 1: read nd (pReg 3) and next (pReg 4)
    let s1 := (s.put (pReg 3) (.ptr nd)).put (pReg 4) next
    have hr1 : (ops [.read (pReg 1) 0 (pReg 3), .read (pReg 1) 1 (pReg 4)] : Script PageRegs 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, r1, hlkS_full, hs0, hs1, s1, Store.put,
        pReg_ne (by decide : (1 : Fin 20) ≠ 3)]
    have hrun1 := ((ops [.read (pReg 1) 0 (pReg 3), .read (pReg 1) 1 (pReg 4)] : Script PageRegs 12).sound (pReg 17) hr1).1
    -- Step 2: pop = freeReg (pReg 1) then copy pReg 4 -> pReg 1
    have hreg1_s1 : s1.reg (pReg 1) = .ptr stkCell := by
      simp [s1, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 4),
        pReg_ne (by decide : (1 : Fin 20) ≠ 3), r1]
    have hlive_s1 : stkCell ∈ s1.heap := by
      change stkCell ∈ s.heap; rw [hheap, Finmap.mem_union]; exact .inl hstkIn
    have hfree := DCH.Unified.Barrier.freeReg_runs s1 (pReg 1) hreg1_s1 hlive_s1
    let s2 : Store PageRegs 12 := ⟨s1.reg, s1.heap.erase stkCell⟩
    let s3 : Store PageRegs 12 := s2.put (pReg 1) next
    have hcp1 : (ops [.assignment (.copy (pReg 4) (pReg 1))] : Script PageRegs 12).exec s2 = some s3 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, s2, s1, s3, Store.put]
    have hrunPop : collectPop.Runs s1 s3 _ _ := Routine.seq_runs (pReg 17) hfree
      ((ops [.assignment (.copy (pReg 4) (pReg 1))] : Script PageRegs 12).sound (pReg 17) hcp1).1
    -- Step 3: redundant copy pReg 4 -> pReg 1
    have hcp2 : (assign (.copy (pReg 4) (pReg 1)) : Script PageRegs 12).exec s3 = some s3 := by
      have hr4 : s3.reg (pReg 4) = next := by
        simp [s3, s2, s1, Store.put, pReg_ne (by decide : (4 : Fin 20) ≠ 1)]
      have heq : s3.put (pReg 1) next = s3 := by
        dsimp [s3, Store.put]; congr 1; funext r; by_cases h : r = pReg 1 <;> simp [h]
      simp [assign, Script.exec, Atom.exec, Assignment.eval, hr4, heq]
    have hrunCp2 := ((assign (.copy (pReg 4) (pReg 1)) : Script PageRegs 12).sound (pReg 17) hcp2).1
    -- Heap decomposition of s3
    let stkRows0 := stkRows.erase stkCell
    have hdisS0_I : stkRows0.Disjoint itemRows := fun k ha hb => hdisSI k (rows_mem_of_mem_erase ha) hb
    have hdisS0_P : stkRows0.Disjoint pg := fun k ha hb => hdisSP k (rows_mem_of_mem_erase ha) hb
    have hdisS0_F : stkRows0.Disjoint frame := fun k ha hb => hdisSF k (rows_mem_of_mem_erase ha) hb
    have hdisS0_rest : stkRows0.Disjoint (itemRows ∪ (pg ∪ frame)) :=
      fun k ha hb => hdisS_rest k (rows_mem_of_mem_erase ha) hb
    have hheap3 : s3.heap = stkRows0 ∪ (itemRows ∪ (pg ∪ frame)) := by
      change s.heap.erase stkCell = _
      rw [hheap]
      apply Finmap.ext_lookup; intro k
      by_cases hk : k = stkCell
      · subst k
        have hnotR : stkCell ∉ itemRows ∪ (pg ∪ frame) := fun m => hdisS_rest stkCell hstkIn m
        rw [Finmap.lookup_erase, Finmap.lookup_union_right (fun m => (Finmap.mem_erase.mp m).1 rfl),
          Finmap.lookup_eq_none.mpr hnotR]
      · rw [Finmap.lookup_erase_ne hk]
        by_cases hks : k ∈ stkRows
        · rw [Finmap.lookup_union_left hks, Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨hk, hks⟩),
            Finmap.lookup_erase_ne hk]
        · have hks0 : k ∉ stkRows0 := fun m => hks (rows_mem_of_mem_erase m)
          rw [Finmap.lookup_union_right hks, Finmap.lookup_union_right hks0]
    have hstk0Keys : stkRows0.keys = stkRest.toFinset := by
      rw [Finmap.keys_erase, hstkKeys, List.toFinset_cons, Finset.erase_insert]
      exact fun m => hfrS (List.mem_toFinset.mp m)
    have hs3Size : s3.size + 1 = s.size := by
      change (s.heap.erase stkCell).keys.card + 1 = s.heap.keys.card
      rw [Finmap.keys_erase]
      exact Finset.card_erase_add_one (Finmap.mem_keys.mpr (by rw [hheap, Finmap.mem_union]; exact .inl hstkIn))
    have hs3Reg1 : s3.reg (pReg 1) = next := by simp [s3, Store.put]
    have hs3Reg2 : s3.reg (pReg 2) = itemW := by
      simp [s3, s2, s1, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 1),
        pReg_ne (by decide : (2 : Fin 20) ≠ 4), pReg_ne (by decide : (2 : Fin 20) ≠ 3), r2]
    have hs3Reg3 : s3.reg (pReg 3) = .ptr nd := by
      simp [s3, s2, s1, Store.put, pReg_ne (by decide : (3 : Fin 20) ≠ 1),
        pReg_ne (by decide : (3 : Fin 20) ≠ 4)]
    have hs3Reg19 : s3.reg (pReg 19) = .nil := by
      simp [s3, s2, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 1),
        pReg_ne (by decide : (19 : Fin 20) ≠ 4), pReg_ne (by decide : (19 : Fin 20) ≠ 3), r19]
    have hpgIn3 : ∀ i r, pg.lookup i = some r → s3.heap.lookup i = some r := by
      intro i r hi
      rw [hheap3]
      exact lookup_union_right hdisS0_rest (lookup_union_right
        (fun k ha hb => (Finmap.mem_union.mp hb).elim (hdisIP k ha) (hdisIF k ha))
        (lookup_union_left hi))
    -- Case split on `htree` (tip vs fork)
    cases htree with
    | @tip e _ loA hiA ndRow hlkNd _ _ hnd2 hnd3 hnd4 hnd5 _ _ _ _ _ hlo hhi _ _ _ =>
      have hlkNd3 := hpgIn3 nd ndRow hlkNd
      let s4 := s3.put (pReg 5) .nil
      have hr4 : ((Script.atom (.read (pReg 3) 3 (pReg 5)) : Script PageRegs 12).exec s3) = some s4 := by
        simp [Script.exec, Atom.exec, hs3Reg3, hlkNd3, hnd3, s4, Store.put]
      have hrun4 := ((Script.atom (.read (pReg 3) 3 (pReg 5)) : Script PageRegs 12).sound (pReg 17) hr4).1
      have htest : (Comparison.equal (pReg 5) (pReg 19)).target s4 = some true := by
        simp [Comparison.target, s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 5), hs3Reg19]
      -- Tip branch: read fields 2, 4, 5
      let s5 := ((s4.put (pReg 6) (.ptr (childAddr e.data))).put (pReg 7) (.ptr loA)).put (pReg 8) (.ptr hiA)
      have hr5 : (ops [.read (pReg 3) 2 (pReg 6), .read (pReg 3) 4 (pReg 7),
          .read (pReg 3) 5 (pReg 8)] : Script PageRegs 12).exec s4 = some s5 := by
        simp [ops, Script.exec, Atom.exec, s4, s5, Store.put,
          pReg_ne (by decide : (3 : Fin 20) ≠ 5), pReg_ne (by decide : (3 : Fin 20) ≠ 6),
          pReg_ne (by decide : (3 : Fin 20) ≠ 7), hs3Reg3, hlkNd3, hnd2, hnd4, hnd5]
      have hrun5 := ((ops [.read (pReg 3) 2 (pReg 6), .read (pReg 3) 4 (pReg 7),
          .read (pReg 3) 5 (pReg 8)] : Script PageRegs 12).sound (pReg 17) hr5).1
      -- Alloc item cell g
      let g := s5.heap.keys.sup Nat.succ
      have hgNot : g ∉ s5.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
      have hgNot3 : g ∉ s3.heap := fun hi => hgNot (Finmap.mem_keys.mpr hi)
      have halloc := DCH.Unified.Barrier.allocReg_runs s5 (pReg 9)
      let s6 : Store PageRegs 12 := ⟨Function.update s5.reg (pReg 9) (.ptr g), s5.heap.insert g (fun _ => .nil)⟩
      let itemRow : Fin 12 → Word :=
        Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
          0 (.ptr (childAddr e.data))) 1 (.ptr loA)) 2 (.ptr hiA)) 10 itemW
      let s7 : Store PageRegs 12 :=
        ⟨Function.update s6.reg (pReg 2) (.ptr g), s5.heap.insert g itemRow⟩
      have hreg6 : s6.reg (pReg 6) = .ptr (childAddr e.data) := by
        simp [s6, s5, Store.put, pReg_ne (by decide : (6 : Fin 20) ≠ 9),
          pReg_ne (by decide : (6 : Fin 20) ≠ 8), pReg_ne (by decide : (6 : Fin 20) ≠ 7)]
      have hreg7 : s6.reg (pReg 7) = .ptr loA := by
        simp [s6, s5, Store.put, pReg_ne (by decide : (7 : Fin 20) ≠ 9),
          pReg_ne (by decide : (7 : Fin 20) ≠ 8)]
      have hreg8 : s6.reg (pReg 8) = .ptr hiA := by
        simp [s6, s5, Store.put, pReg_ne (by decide : (8 : Fin 20) ≠ 9)]
      have hreg2_6 : s6.reg (pReg 2) = itemW := by
        simp [s6, s5, s4, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 9),
          pReg_ne (by decide : (2 : Fin 20) ≠ 8), pReg_ne (by decide : (2 : Fin 20) ≠ 7),
          pReg_ne (by decide : (2 : Fin 20) ≠ 6), pReg_ne (by decide : (2 : Fin 20) ≠ 5), hs3Reg2]
      have hwEmit : (ops [.write (pReg 9) 0 (pReg 6), .write (pReg 9) 1 (pReg 7),
          .write (pReg 9) 2 (pReg 8), .write (pReg 9) 10 (pReg 2),
          .assignment (.copy (pReg 9) (pReg 2))] : Script PageRegs 12).exec s6 = some s7 := by
        have hreg9 : s6.reg (pReg 9) = .ptr g := by simp [s6]
        have hh6 : s6.heap = s5.heap.insert g (fun _ => .nil) := rfl
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          hreg9, hreg6, hreg7, hreg8, hreg2_6, hh6, Finmap.insert_insert, s7, itemRow]
      have hrunEmit : collectEmit.Runs s5 s7 _ _ := Routine.seq_runs (pReg 17) halloc
        ((ops [.write (pReg 9) 0 (pReg 6), .write (pReg 9) 1 (pReg 7),
          .write (pReg 9) 2 (pReg 8), .write (pReg 9) 10 (pReg 2),
          .assignment (.copy (pReg 9) (pReg 2))] : Script PageRegs 12).sound (pReg 17) hwEmit).1
      have hrunTip : collectTipBranch.Runs s4 s7 _ _ := Routine.seq_runs (pReg 17) hrun5 hrunEmit
      have hrunBr := Routine.branch_runs (P := collectTipBranch) (Q := collectForkBranch) htest hrunTip
      have hrunVisit : collectVisit.Runs s s7 _ _ := Routine.seq_runs (pReg 17) hrun1
        (Routine.seq_runs (pReg 17) hrunPop
          (Routine.seq_runs (pReg 17) hrunCp2
            (Routine.seq_runs (pReg 17) hrun4 hrunBr)))
      -- Flag refresh branch
      have hs7Reg1 : s7.reg (pReg 1) = next := by
        simp [s7, s6, s5, s4, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 2),
          pReg_ne (by decide : (1 : Fin 20) ≠ 9), pReg_ne (by decide : (1 : Fin 20) ≠ 8),
          pReg_ne (by decide : (1 : Fin 20) ≠ 7), pReg_ne (by decide : (1 : Fin 20) ≠ 6),
          pReg_ne (by decide : (1 : Fin 20) ≠ 5), hs3Reg1]
      have hs7Reg19 : s7.reg (pReg 19) = .nil := by
        simp [s7, s6, s5, s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 2),
          pReg_ne (by decide : (19 : Fin 20) ≠ 9), pReg_ne (by decide : (19 : Fin 20) ≠ 8),
          pReg_ne (by decide : (19 : Fin 20) ≠ 7), pReg_ne (by decide : (19 : Fin 20) ≠ 6),
          pReg_ne (by decide : (19 : Fin 20) ≠ 5), hs3Reg19]
      let flagVal := stackFlag ws
      let s8 := s7.put (pReg 14) flagVal
      have hflagRun : collectFlag.Runs s7 s8 2 s7.size := by
        cases htailS with
        | nil =>
          have htF : (Comparison.equal (pReg 1) (pReg 19)).target s7 = some true := by
            simp [Comparison.target, hs7Reg1, hs7Reg19]
          have hc : (assign (.constant 1 (pReg 14)) : Script PageRegs 12).exec s7 = some s8 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, s8, flagVal, stackFlag]
          exact (Routine.branch_runs htF ((assign (.constant 1 (pReg 14))).sound (pReg 17) hc).1).mono
            (by simp [assign, Script.cost]) (by simp)
        | cons _ _ _ _ _ _ _ =>
          have htF : (Comparison.equal (pReg 1) (pReg 19)).target s7 = some false := by
            simp [Comparison.target, hs7Reg1, hs7Reg19]
          have hc : (assign (.clear (pReg 14)) : Script PageRegs 12).exec s7 = some s8 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, s8, flagVal, stackFlag]
          exact (Routine.branch_runs htF ((assign (.clear (pReg 14))).sound (pReg 17) hc).1).mono
            (by simp [assign, Script.cost]) (by simp)
      have hrunStep : collectStep.Runs s s8 _ _ := Routine.seq_runs (pReg 17) hrunVisit hflagRun
      -- New itemRows' = itemRows.insert g itemRow
      let itemRows' := itemRows.insert g itemRow
      have hgNotS0 : g ∉ stkRows0 := fun m => hgNot3 (by rw [hheap3, Finmap.mem_union]; exact .inl m)
      have hgNotI : g ∉ itemRows := fun m => hgNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inl m))
      have hgNotP : g ∉ pg := fun m => hgNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inl m)))
      have hgNotF : g ∉ frame := fun m => hgNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inr m)))
      have hdisS0_I' : stkRows0.Disjoint itemRows' := fun k ha hb => by
        rcases Finmap.mem_insert.mp hb with rfl | hb'
        · exact hgNotS0 ha
        · exact hdisS0_I k ha hb'
      have hdisI'_P : itemRows'.Disjoint pg := fun k ha hb => by
        rcases Finmap.mem_insert.mp ha with rfl | ha'
        · exact hgNotP hb
        · exact hdisIP k ha' hb
      have hdisI'_F : itemRows'.Disjoint frame := fun k ha hb => by
        rcases Finmap.mem_insert.mp ha with rfl | ha'
        · exact hgNotF hb
        · exact hdisIF k ha' hb
      have hheap8 : s8.heap = stkRows0 ∪ (itemRows' ∪ (pg ∪ frame)) := by
        change s3.heap.insert g itemRow = _
        rw [hheap3]
        apply Finmap.ext_lookup; intro k
        by_cases hk : k = g
        · subst hk
          rw [Finmap.lookup_insert, Finmap.lookup_union_right hgNotS0,
            Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hk]
          by_cases hks : k ∈ stkRows0
          · rw [Finmap.lookup_union_left hks, Finmap.lookup_union_left hks]
          · rw [Finmap.lookup_union_right hks, Finmap.lookup_union_right hks]
            by_cases hki : k ∈ itemRows
            · rw [Finmap.lookup_union_left hki,
                Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hki)),
                Finmap.lookup_insert_of_ne _ hk]
            · have hki' : k ∉ itemRows' := fun m => (Finmap.mem_insert.mp m).elim hk hki
              rw [Finmap.lookup_union_right hki, Finmap.lookup_union_right hki']
      have hsubItems : ∀ i r, (itemRows ∪ (pg ∪ frame)).lookup i = some r →
          (itemRows' ∪ (pg ∪ frame)).lookup i = some r := by
        intro i r hi
        have hne : i ≠ g := fun h => by
          subst h; exact hgNot3 (by rw [hheap3, Finmap.mem_union]; exact .inr (Finmap.mem_of_lookup_eq_some hi))
        by_cases hki : i ∈ itemRows
        · rw [Finmap.lookup_union_left hki] at hi
          rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hki)),
            Finmap.lookup_insert_of_ne _ hne, hi]
        · have hki' : i ∉ itemRows' := fun m => (Finmap.mem_insert.mp m).elim hne hki
          rw [Finmap.lookup_union_right hki] at hi
          rw [Finmap.lookup_union_right hki', hi]
      have hpgSub' : ∀ i r, pg.lookup i = some r → (itemRows' ∪ (pg ∪ frame)).lookup i = some r := by
        intro i r hi
        exact lookup_union_right (fun k ha hb => (Finmap.mem_union.mp hb).elim (hdisI'_P k ha) (hdisI'_F k ha))
          (lookup_union_left hi)
      have htkSub' : ∀ i r, tickets.lookup i = some r → (itemRows' ∪ (pg ∪ frame)).lookup i = some r := by
        intro i r hi
        exact lookup_union_right (fun k ha hb => (Finmap.mem_union.mp hb).elim (hdisI'_P k ha) (hdisI'_F k ha))
          (htk i r hi)
      have hitems' : ItemList12 childAddr tickets (itemRows' ∪ (pg ∪ frame)) (e :: acc) (.ptr g) (g :: itemAddrs) := by
        obtain ⟨rLo, hloLk, hloRest⟩ := hlo
        obtain ⟨rHi, hhiLk, hhiRest⟩ := hhi
        refine .cons itemRow ?_ ?_ ?_ ?_ ?_ ⟨rLo, hpgSub' _ _ hloLk, hloRest⟩
          ⟨rHi, hpgSub' _ _ hhiLk, hhiRest⟩ (fun m => hgNotI (Finmap.mem_keys.mp (hitemKeys ▸ List.mem_toFinset.mpr m)))
          (hitems.mono hsubItems)
        · rw [Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
        · simp [itemRow]
        · simp [itemRow]
        · simp [itemRow]
        · simp [itemRow]
      have hs8Size : s8.size = s.size := by
        change (s3.heap.insert g itemRow).keys.card = s.heap.keys.card
        rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgNot3 (Finmap.mem_keys.mp m))]
        exact hs3Size
      have hs6Size : s6.size = s.size := by
        change (s3.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card
        rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgNot3 (Finmap.mem_keys.mp m))]
        exact hs3Size
      have hs7Size : s7.size = s.size := hs8Size
      have hs1Size : s1.size = s.size := rfl
      have hs2Size : s2.size = s3.size := rfl
      have hs4Size : s4.size = s3.size := rfl
      have hs5Size : s5.size = s3.size := rfl
      refine ⟨s8, stkRows0, itemRows', ws, next, .ptr g, stkRest, g :: itemAddrs, e :: acc,
        hrunStep.mono (by simp [Script.cost, ops, assign]) (by omega),
        by omega, by simp [workUnits, pageDirUnits]; omega,
        by simp [emitItems, pageItems], hheap8,
        hdisS0_I', hdisS0_P, hdisS0_F, hdisI'_P, hdisI'_F,
        hstk0Keys, by rw [rows_keys_insert_eq, hitemKeys, List.toFinset_cons],
        htailS, hitems',
        by simp [s8, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 14), hs7Reg1],
        by simp [s8, s7, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 14)],
        by simp [s8, Store.put, flagVal],
        by simp [s8, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14), hs7Reg19]⟩
    | @fork lo hi a b l r _ lNd rNd loA hiA aA bA lSet rSet ndRow hlkNd _ _ hnd2 hnd3 _ _ _ _ _ _ _ _ _ _ _ hl hr _ _ _ =>
      have hlkNd3 := hpgIn3 nd ndRow hlkNd
      let s4 := s3.put (pReg 5) (.ptr rNd)
      have hr4 : ((Script.atom (.read (pReg 3) 3 (pReg 5)) : Script PageRegs 12).exec s3) = some s4 := by
        simp [Script.exec, Atom.exec, hs3Reg3, hlkNd3, hnd3, s4, Store.put]
      have hrun4 := ((Script.atom (.read (pReg 3) 3 (pReg 5)) : Script PageRegs 12).sound (pReg 17) hr4).1
      have htest : (Comparison.equal (pReg 5) (pReg 19)).target s4 = some false := by
        simp [Comparison.target, s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 5), hs3Reg19]
      -- Fork branch: read lNd -> pReg 6
      let s5 := s4.put (pReg 6) (.ptr lNd)
      have hr5 : ((Script.atom (.read (pReg 3) 2 (pReg 6)) : Script PageRegs 12).exec s4) = some s5 := by
        simp [Script.exec, Atom.exec, s4, s5, Store.put,
          pReg_ne (by decide : (3 : Fin 20) ≠ 5), hs3Reg3, hlkNd3, hnd2]
      have hrun5 := ((Script.atom (.read (pReg 3) 2 (pReg 6)) : Script PageRegs 12).sound (pReg 17) hr5).1
      -- Push left cell gL
      let gL := s5.heap.keys.sup Nat.succ
      have hgLNot : gL ∉ s5.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
      have hgLNot3 : gL ∉ s3.heap := fun hi => hgLNot (Finmap.mem_keys.mpr hi)
      have hallocL := DCH.Unified.Barrier.allocReg_runs s5 (pReg 7)
      let s6 : Store PageRegs 12 := ⟨Function.update s5.reg (pReg 7) (.ptr gL), s5.heap.insert gL (fun _ => .nil)⟩
      let rowL : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr lNd)) 1 next
      let s7 : Store PageRegs 12 := ⟨Function.update s6.reg (pReg 1) (.ptr gL), s5.heap.insert gL rowL⟩
      have hreg6_6 : s6.reg (pReg 6) = .ptr lNd := by
        simp [s6, s5, Store.put, pReg_ne (by decide : (6 : Fin 20) ≠ 7)]
      have hreg1_6 : s6.reg (pReg 1) = next := by
        simp [s6, s5, s4, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 7),
          pReg_ne (by decide : (1 : Fin 20) ≠ 6), pReg_ne (by decide : (1 : Fin 20) ≠ 5), hs3Reg1]
      have hwL : (ops [.write (pReg 7) 0 (pReg 6), .write (pReg 7) 1 (pReg 1),
          .assignment (.copy (pReg 7) (pReg 1))] : Script PageRegs 12).exec s6 = some s7 := by
        have hreg7 : s6.reg (pReg 7) = .ptr gL := by simp [s6]
        have hh6 : s6.heap = s5.heap.insert gL (fun _ => .nil) := rfl
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          hreg7, hreg6_6, hreg1_6, hh6, Finmap.insert_insert, s7, rowL]
      have hrunPushL : collectPushLeft.Runs s5 s7 8 s.size :=
        (Routine.seq_runs (pReg 17) hallocL
          ((ops [.write (pReg 7) 0 (pReg 6), .write (pReg 7) 1 (pReg 1),
            .assignment (.copy (pReg 7) (pReg 1))] : Script PageRegs 12).sound (pReg 17) hwL).1).mono
          (by simp [Script.cost, ops]) (by
            have h5 : s5.size = s3.size := rfl
            have h6 : s6.size = s.size := by
              change (s3.heap.insert gL (fun _ => .nil)).keys.card = s.heap.keys.card
              rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgLNot3 (Finmap.mem_keys.mp m))]
              exact hs3Size
            omega)
      -- Push right cell gR
      let gR := s7.heap.keys.sup Nat.succ
      have hgRNot : gR ∉ s7.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
      have hgRNot7 : gR ∉ s7.heap := fun hi => hgRNot (Finmap.mem_keys.mpr hi)
      have hgRneL : gR ≠ gL := fun h => hgRNot7 (by change gR ∈ s3.heap.insert gL rowL; rw [h]; exact rows_mem_insert_self ..)
      have hgRNot3 : gR ∉ s3.heap := fun hi => hgRNot7 (Finmap.mem_insert.mpr (.inr hi))
      have hallocR := DCH.Unified.Barrier.allocReg_runs s7 (pReg 8)
      let s8 : Store PageRegs 12 := ⟨Function.update s7.reg (pReg 8) (.ptr gR), s7.heap.insert gR (fun _ => .nil)⟩
      let rowR : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr rNd)) 1 (.ptr gL)
      let s9 : Store PageRegs 12 := ⟨Function.update s8.reg (pReg 1) (.ptr gR), s7.heap.insert gR rowR⟩
      have hreg5_8 : s8.reg (pReg 5) = .ptr rNd := by
        simp [s8, s7, s6, s5, s4, Store.put, pReg_ne (by decide : (5 : Fin 20) ≠ 8),
          pReg_ne (by decide : (5 : Fin 20) ≠ 1), pReg_ne (by decide : (5 : Fin 20) ≠ 7),
          pReg_ne (by decide : (5 : Fin 20) ≠ 6)]
      have hreg1_8 : s8.reg (pReg 1) = .ptr gL := by
        simp [s8, s7, pReg_ne (by decide : (1 : Fin 20) ≠ 8)]
      have hwR : (ops [.write (pReg 8) 0 (pReg 5), .write (pReg 8) 1 (pReg 1),
          .assignment (.copy (pReg 8) (pReg 1))] : Script PageRegs 12).exec s8 = some s9 := by
        have hreg8 : s8.reg (pReg 8) = .ptr gR := by simp [s8]
        have hh8 : s8.heap = s7.heap.insert gR (fun _ => .nil) := rfl
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          hreg8, hreg5_8, hreg1_8, hh8, Finmap.insert_insert, s9, rowR]
      have hrunPushR : collectPushRight.Runs s7 s9 8 (s.size + 1) :=
        (Routine.seq_runs (pReg 17) hallocR
          ((ops [.write (pReg 8) 0 (pReg 5), .write (pReg 8) 1 (pReg 1),
            .assignment (.copy (pReg 8) (pReg 1))] : Script PageRegs 12).sound (pReg 17) hwR).1).mono
          (by simp [Script.cost, ops]) (by
            have h7 : s7.size = s.size := by
              change (s3.heap.insert gL rowL).keys.card = s.heap.keys.card
              rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgLNot3 (Finmap.mem_keys.mp m))]
              exact hs3Size
            have h8 : s8.size = s.size + 1 := by
              change (s7.heap.insert gR (fun _ => .nil)).keys.card = s.heap.keys.card + 1
              rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgRNot7 (Finmap.mem_keys.mp m))]
              exact congrArg (· + 1) h7
            omega)
      have hrunFork : collectForkBranch.Runs s4 s9 20 (s.size + 1) :=
        (Routine.seq_runs (pReg 17) hrun5 (Routine.seq_runs (pReg 17) hrunPushL hrunPushR)).mono
          (by simp [Script.cost]) (by have h4 : s4.size = s3.size := rfl; omega)
      have hrunBr := (Routine.branch_runs (P := collectTipBranch) (Q := collectForkBranch) htest hrunFork).mono
        le_rfl (by have h4 : s4.size = s3.size := rfl; exact max_le (by omega) le_rfl)
      have hrunVisit : collectVisit.Runs s s9 40 (s.size + 1) :=
        (Routine.seq_runs (pReg 17) hrun1
          (Routine.seq_runs (pReg 17) hrunPop
            (Routine.seq_runs (pReg 17) hrunCp2
              (Routine.seq_runs (pReg 17) hrun4 hrunBr)))).mono
          (by simp [Script.cost, ops, assign]) (by
            have h1 : s1.size = s.size := rfl
            have h2 : s2.size = s3.size := rfl
            omega)
      -- Flag refresh: pReg 1 = .ptr gR ≠ .nil -> pReg 14 := .nil
      have hs9Reg1 : s9.reg (pReg 1) = .ptr gR := by simp [s9]
      have hs9Reg2 : s9.reg (pReg 2) = itemW := by
        simp [s9, s8, s7, s6, s5, s4, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 1),
          pReg_ne (by decide : (2 : Fin 20) ≠ 8), pReg_ne (by decide : (2 : Fin 20) ≠ 7),
          pReg_ne (by decide : (2 : Fin 20) ≠ 6), pReg_ne (by decide : (2 : Fin 20) ≠ 5), hs3Reg2]
      have hs9Reg19 : s9.reg (pReg 19) = .nil := by
        simp [s9, s8, s7, s6, s5, s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 1),
          pReg_ne (by decide : (19 : Fin 20) ≠ 8), pReg_ne (by decide : (19 : Fin 20) ≠ 7),
          pReg_ne (by decide : (19 : Fin 20) ≠ 6), pReg_ne (by decide : (19 : Fin 20) ≠ 5), hs3Reg19]
      let s10 := s9.put (pReg 14) .nil
      have htF : (Comparison.equal (pReg 1) (pReg 19)).target s9 = some false := by
        simp [Comparison.target, hs9Reg1, hs9Reg19]
      have hc : (assign (.clear (pReg 14)) : Script PageRegs 12).exec s9 = some s10 := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, s10]
      have hflagRun : collectFlag.Runs s9 s10 2 s9.size :=
        (Routine.branch_runs (P := (assign (.constant 1 (pReg 14))).code (pReg 17))
          (Q := (assign (.clear (pReg 14))).code (pReg 17))
          htF ((assign (.clear (pReg 14))).sound (pReg 17) hc).1).mono
          (by simp [assign, Script.cost]) (by simp)
      have hrunStep : collectStep.Runs s s10 43 (s.size + 1) :=
        (Routine.seq_runs (pReg 17) hrunVisit hflagRun).mono (by omega) (by
          have h7 : s7.size = s.size := by
            change (s3.heap.insert gL rowL).keys.card = s.heap.keys.card
            rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgLNot3 (Finmap.mem_keys.mp m))]
            exact hs3Size
          have h9 : s9.size = s.size + 1 := by
            change (s7.heap.insert gR rowR).keys.card = s.heap.keys.card + 1
            rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgRNot7 (Finmap.mem_keys.mp m))]
            exact congrArg (· + 1) h7
          omega)
      -- New stkRows' = (stkRows0.insert gL rowL).insert gR rowR
      let stkRowsL := stkRows0.insert gL rowL
      let stkRows' := stkRowsL.insert gR rowR
      have hgLNotS0 : gL ∉ stkRows0 := fun m => hgLNot3 (by rw [hheap3, Finmap.mem_union]; exact .inl m)
      have hgLNotI : gL ∉ itemRows := fun m => hgLNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inl m))
      have hgLNotP : gL ∉ pg := fun m => hgLNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inl m)))
      have hgLNotF : gL ∉ frame := fun m => hgLNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inr m)))
      have hgRNotS0 : gR ∉ stkRows0 := fun m => hgRNot3 (by rw [hheap3, Finmap.mem_union]; exact .inl m)
      have hgRNotSL : gR ∉ stkRowsL := fun m => (Finmap.mem_insert.mp m).elim hgRneL hgRNotS0
      have hgRNotI : gR ∉ itemRows := fun m => hgRNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inl m))
      have hgRNotP : gR ∉ pg := fun m => hgRNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inl m)))
      have hgRNotF : gR ∉ frame := fun m => hgRNot3 (by rw [hheap3, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inr m)))
      have hdisS'_I : stkRows'.Disjoint itemRows := fun k ha hb => by
        rcases Finmap.mem_insert.mp ha with rfl | h1
        · exact hgRNotI hb
        · rcases Finmap.mem_insert.mp h1 with rfl | h2
          · exact hgLNotI hb
          · exact hdisS0_I k h2 hb
      have hdisS'_P : stkRows'.Disjoint pg := fun k ha hb => by
        rcases Finmap.mem_insert.mp ha with rfl | h1
        · exact hgRNotP hb
        · rcases Finmap.mem_insert.mp h1 with rfl | h2
          · exact hgLNotP hb
          · exact hdisS0_P k h2 hb
      have hdisS'_F : stkRows'.Disjoint frame := fun k ha hb => by
        rcases Finmap.mem_insert.mp ha with rfl | h1
        · exact hgRNotF hb
        · rcases Finmap.mem_insert.mp h1 with rfl | h2
          · exact hgLNotF hb
          · exact hdisS0_F k h2 hb
      have hheap10 : s10.heap = stkRows' ∪ (itemRows ∪ (pg ∪ frame)) := by
        change (s3.heap.insert gL rowL).insert gR rowR = _
        rw [hheap3]
        apply Finmap.ext_lookup; intro k
        by_cases hkR : k = gR
        · subst hkR
          rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hkR]
          by_cases hkL : k = gL
          · subst hkL
            rw [Finmap.lookup_insert,
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (rows_mem_insert_self ..))),
              Finmap.lookup_insert_of_ne _ hkR, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hkL]
            by_cases hks : k ∈ stkRows0
            · rw [Finmap.lookup_union_left hks,
                Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr hks)))),
                Finmap.lookup_insert_of_ne _ hkR, Finmap.lookup_insert_of_ne _ hkL]
            · have hks' : k ∉ stkRows' := fun m =>
                (Finmap.mem_insert.mp m).elim hkR (fun m' => (Finmap.mem_insert.mp m').elim hkL hks)
              rw [Finmap.lookup_union_right hks, Finmap.lookup_union_right hks']
      have heraseL : stkRowsL.erase gL = stkRows0 := by
        apply Finmap.ext_lookup; intro k
        by_cases hk : k = gL
        · subst hk; rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr hgLNotS0]
        · rw [Finmap.lookup_erase_ne hk, Finmap.lookup_insert_of_ne _ hk]
      have heraseR : stkRows'.erase gR = stkRowsL := by
        apply Finmap.ext_lookup; intro k
        by_cases hk : k = gR
        · subst hk; rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr hgRNotSL]
        · rw [Finmap.lookup_erase_ne hk, Finmap.lookup_insert_of_ne _ hk]
      have hstkL : CollectStack12 childAddr tickets pg stkRowsL ((l, lNd, lSet) :: ws) (.ptr gL) (gL :: stkRest) :=
        .cons (next := next) rowL (Finmap.lookup_insert ..) (by simp [rowL]) (by simp [rowL]) hl
          (fun m => hgLNotS0 (Finmap.mem_keys.mp (hstk0Keys ▸ List.mem_toFinset.mpr m)))
          (by rw [heraseL]; exact htailS)
      have hstk' : CollectStack12 childAddr tickets pg stkRows'
          ((r, rNd, rSet) :: (l, lNd, lSet) :: ws) (.ptr gR) (gR :: gL :: stkRest) :=
        .cons (next := .ptr gL) rowR (Finmap.lookup_insert ..) (by simp [rowR]) (by simp [rowR]) hr
          (fun m => (List.mem_cons.mp m).elim hgRneL
            (fun m' => hgRNotS0 (Finmap.mem_keys.mp (hstk0Keys ▸ List.mem_toFinset.mpr m'))))
          (by rw [heraseR]; exact hstkL)
      have hs7Size : s7.size = s.size := by
        change (s3.heap.insert gL rowL).keys.card = s.heap.keys.card
        rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgLNot3 (Finmap.mem_keys.mp m))]
        exact hs3Size
      have hs9Size : s9.size = s.size + 1 := by
        change (s7.heap.insert gR rowR).keys.card = s.heap.keys.card + 1
        rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hgRNot7 (Finmap.mem_keys.mp m))]
        exact congrArg (· + 1) hs7Size
      have hs10Size : s10.size = s.size + 1 := hs9Size
      refine ⟨s10, stkRows', itemRows, (r, rNd, rSet) :: (l, lNd, lSet) :: ws,
        .ptr gR, itemW, gR :: gL :: stkRest, itemAddrs, acc,
        hrunStep.mono (by omega) le_rfl,
        by rw [hs10Size], by simp [workUnits, pageDirUnits]; omega,
        by simp [emitItems, pageItems, List.append_assoc], hheap10,
        hdisS'_I, hdisS'_P, hdisS'_F, hdisIP, hdisIF,
        by rw [rows_keys_insert_eq, rows_keys_insert_eq, hstk0Keys, List.toFinset_cons, List.toFinset_cons],
        hitemKeys, hstk', hitems,
        by simp [s10, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 14), hs9Reg1],
        by simp [s10, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 14), hs9Reg2],
        by simp [s10, Store.put, stackFlag],
        by simp [s10, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14), hs9Reg19]⟩

private theorem collectLoop_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg frame : Rows 12} (n : ℕ) :
    ∀ {stkRows itemRows : Rows 12}
      {ws : List (RecordKeys.Page α × ℕ × Finset ℕ)}
      {stkW itemW : Word} {stkAddrs itemAddrs : List ℕ}
      {acc : List (RecordKeys.Item α)}
      (s : Store PageRegs 12),
      workUnits ws ≤ n →
      s.heap = stkRows ∪ (itemRows ∪ (pg ∪ frame)) →
      stkRows.Disjoint itemRows → stkRows.Disjoint pg → stkRows.Disjoint frame →
      itemRows.Disjoint pg → itemRows.Disjoint frame → pg.Disjoint frame →
      stkRows.keys = stkAddrs.toFinset → itemRows.keys = itemAddrs.toFinset →
      (∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r) →
      CollectStack12 childAddr tickets pg stkRows ws stkW stkAddrs →
      ItemList12 childAddr tickets (itemRows ∪ (pg ∪ frame)) acc itemW itemAddrs →
      s.reg (pReg 1) = stkW → s.reg (pReg 2) = itemW →
      s.reg (pReg 14) = stackFlag ws → s.reg (pReg 19) = .nil →
      ∃ (t : Store PageRegs 12) (itemRows' : Rows 12) (itemAddrs' : List ℕ),
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) collectStep).Runs s t
          (50 * workUnits ws + 1) (s.size + workUnits ws) ∧
        t.heap = itemRows' ∪ (pg ∪ frame) ∧
        itemRows'.Disjoint pg ∧ itemRows'.Disjoint frame ∧
        itemRows'.keys = itemAddrs'.toFinset ∧
        ItemList12 childAddr tickets t.heap (emitItems ws acc) (t.reg (pReg 2)) itemAddrs' ∧
        t.reg (pReg 19) = .nil := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro stkRows itemRows ws stkW itemW stkAddrs itemAddrs acc s hn
      hheap hdisSI hdisSP hdisSF hdisIP hdisIF hdisPF hstkKeys hitemKeys htk
      hstk hitems r1 r2 r14 r19
    cases hstk with
    | nil =>
      have hstkEmpty : stkRows = ∅ := by
        apply Finmap.ext_lookup; intro k
        exact Finmap.lookup_eq_none.mpr fun m => by
          have := Finmap.mem_keys.mpr m
          rw [hstkKeys] at this; simp at this
      have hdone : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
        simp [Comparison.target, r14, r19, stackFlag]
      have hstop := Routine.while_done (reg := pReg 17) (body := collectStep) hdone
      have hheap' : s.heap = itemRows ∪ (pg ∪ frame) := by
        rw [hheap, hstkEmpty]; ext i; simp
      exact ⟨s, itemRows, itemAddrs, hstop.mono (by simp [workUnits]) (by simp [workUnits]),
        hheap', hdisIP, hdisIF, hitemKeys, by rw [hheap', r2]; exact hitems, r19⟩
    | @cons _ q nd qSet ws' stkCell next stkRest sRow hlkS hs0 hs1 htree hfrS htailS =>
      have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
        simp [Comparison.target, r14, r19, stackFlag]
      have hstkFull : CollectStack12 childAddr tickets pg stkRows ((q, nd, qSet) :: ws') (.ptr stkCell) (stkCell :: stkRest) :=
        .cons sRow hlkS hs0 hs1 htree hfrS htailS
      obtain ⟨u, stkRows1, itemRows1, ws1, stkW1, itemW1, stkAddrs1, itemAddrs1, acc1,
        hstep, huSize, hwu, hemit, hheap1, hdisSI1, hdisSP1, hdisSF1, hdisIP1, hdisIF1,
        hstkKeys1, hitemKeys1, hstk1, hitems1, hr1', hr2', hr14', hr19'⟩ :=
        collectStep_runs s hheap hdisSI hdisSP hdisSF hdisIP hdisIF hdisPF
          hstkKeys hitemKeys htk hstkFull hitems r1 r2 r19
      have hlt : workUnits ws1 < n := by cases q <;> dsimp only at hwu <;> omega
      obtain ⟨t, itemRows', itemAddrs', hrest, hheap', hdisIP', hdisIF', hitemKeys', hitems', hr19''⟩ :=
        ih (workUnits ws1) hlt u le_rfl hheap1 hdisSI1 hdisSP1 hdisSF1 hdisIP1 hdisIF1 hdisPF
          hstkKeys1 hitemKeys1 htk hstk1 hitems1 hr1' hr2' hr14' hr19'
      have hcomb := Routine.while_step hgo hstep hrest
      refine ⟨t, itemRows', itemAddrs', ?_, hheap', hdisIP', hdisIF', hitemKeys',
        by rw [← hemit]; exact hitems', hr19''⟩
      exact hcomb.mono (by cases q <;> dsimp only at hwu <;> omega)
        (by cases q <;> dsimp only at huSize hwu <;> omega)

theorem collectPage12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    (p : RecordKeys.Page α) (root : ℕ) (S : Finset ℕ)
    (s : Store PageRegs 12)
    (hheap : s.heap = pg ∪ frame) (hdisPF : pg.Disjoint frame)
    (htk : ∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r)
    (ht : PageTree childAddr tickets pg p root S)
    (r0 : s.reg (pReg 0) = .ptr root)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (itemRows : Rows 12) (itemAddrs : List ℕ),
      collectPage12.Runs s t (collectWork p) (s.size + pageDirUnits p + 4) ∧
      collectWork p ≤ 60 * pageDirUnits p + 30 ∧
      t.heap = itemRows ∪ (pg ∪ frame) ∧
      itemRows.Disjoint pg ∧ itemRows.Disjoint frame ∧
      itemRows.keys = itemAddrs.toFinset ∧
      ItemList12 childAddr tickets t.heap (pageItems p) (t.reg (pReg 0)) itemAddrs ∧
      Arena.SpineAt (F := 10) 10 itemRows itemAddrs ∧
      t.reg (pReg 19) = .nil := by
  -- 1. clear pReg 2
  let s1 := s.put (pReg 2) .nil
  have hcl : (assign (.clear (pReg 2)) : Script PageRegs 12).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, s1]
  have hrun1 := ((assign (.clear (pReg 2)) : Script PageRegs 12).sound (pReg 17) hcl).1
  -- 2. init: alloc s0, write [0] := root, [1] := nil, pReg 1 := ptr s0, pReg 14 := nil
  let g0 := s1.heap.keys.sup Nat.succ
  have hg0Not : g0 ∉ s1.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hg0NotS : g0 ∉ s.heap := fun hi => hg0Not (Finmap.mem_keys.mpr hi)
  have halloc := DCH.Unified.Barrier.allocReg_runs s1 (pReg 6)
  let s2 : Store PageRegs 12 := ⟨Function.update s1.reg (pReg 6) (.ptr g0), s1.heap.insert g0 (fun _ => .nil)⟩
  let row0 : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr root)) 1 .nil
  let s3 : Store PageRegs 12 :=
    ⟨Function.update (Function.update s2.reg (pReg 1) (.ptr g0)) (pReg 14) .nil, s1.heap.insert g0 row0⟩
  have hreg0_2 : s2.reg (pReg 0) = .ptr root := by
    simp [s2, s1, Store.put, pReg_ne (by decide : (0 : Fin 20) ≠ 6),
      pReg_ne (by decide : (0 : Fin 20) ≠ 2), r0]
  have hreg19_2 : s2.reg (pReg 19) = .nil := by
    simp [s2, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 6),
      pReg_ne (by decide : (19 : Fin 20) ≠ 2), r19]
  have hinitExec : (ops [.write (pReg 6) 0 (pReg 0), .write (pReg 6) 1 (pReg 19),
      .assignment (.copy (pReg 6) (pReg 1)), .assignment (.clear (pReg 14))] : Script PageRegs 12).exec s2 = some s3 := by
    have hreg6_2 : s2.reg (pReg 6) = .ptr g0 := by simp [s2]
    have hh2 : s2.heap = s1.heap.insert g0 (fun _ => .nil) := rfl
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hreg6_2, hreg0_2, hreg19_2, hh2, Finmap.insert_insert, s3, row0]
  have hrunInit := Routine.seq_runs (pReg 17) halloc
    ((ops [.write (pReg 6) 0 (pReg 0), .write (pReg 6) 1 (pReg 19),
      .assignment (.copy (pReg 6) (pReg 1)), .assignment (.clear (pReg 14))] : Script PageRegs 12).sound (pReg 17) hinitExec).1
  let stk0 : Rows 12 := (∅ : Rows 12).insert g0 row0
  have hg0P : g0 ∉ pg := fun m => hg0NotS (by rw [hheap, Finmap.mem_union]; exact .inl m)
  have hg0F : g0 ∉ frame := fun m => hg0NotS (by rw [hheap, Finmap.mem_union]; exact .inr m)
  have hdisS0_E : stk0.Disjoint (∅ : Rows 12) := fun _ _ h => (Finmap.notMem_empty h).elim
  have hdisS0_P : stk0.Disjoint pg := fun k ha hb => by
    rcases Finmap.mem_insert.mp ha with rfl | h
    · exact hg0P hb
    · exact (Finmap.notMem_empty h).elim
  have hdisS0_F : stk0.Disjoint frame := fun k ha hb => by
    rcases Finmap.mem_insert.mp ha with rfl | h
    · exact hg0F hb
    · exact (Finmap.notMem_empty h).elim
  have hdisE_P : (∅ : Rows 12).Disjoint pg := fun _ h _ => (Finmap.notMem_empty h).elim
  have hdisE_F : (∅ : Rows 12).Disjoint frame := fun _ h _ => (Finmap.notMem_empty h).elim
  have hheap3 : s3.heap = stk0 ∪ ((∅ : Rows 12) ∪ (pg ∪ frame)) := by
    change s.heap.insert g0 row0 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = g0
    · subst hk
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hknot : k ∉ stk0 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hknot,
        Finmap.lookup_union_right Finmap.notMem_empty]
  have herase0 : stk0.erase g0 = ∅ := by
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = g0
    · subst hk; simp [Finmap.lookup_erase]
    · simp [stk0, Finmap.lookup_erase_ne hk, Finmap.lookup_insert_of_ne _ hk]
  have hstk0 : CollectStack12 childAddr tickets pg stk0 [(p, root, S)] (.ptr g0) [g0] :=
    .cons (next := .nil) row0 (Finmap.lookup_insert ..) (by simp [row0]) (by simp [row0]) ht (by simp)
      (herase0 ▸ .nil)
  have hs1Size : s1.size = s.size := rfl
  have hs2Size : s2.size = s.size + 1 := by
    change (s.heap.insert g0 (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hg0NotS (Finmap.mem_keys.mp m))]
  have hs3Size : s3.size = s.size + 1 := by
    change (s.heap.insert g0 row0).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem (fun m => hg0NotS (Finmap.mem_keys.mp m))]
  have hs3Reg1 : s3.reg (pReg 1) = .ptr g0 := by
    simp [s3, pReg_ne (by decide : (1 : Fin 20) ≠ 14)]
  have hs3Reg2 : s3.reg (pReg 2) = .nil := by
    simp [s3, s2, s1, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 14),
      pReg_ne (by decide : (2 : Fin 20) ≠ 1), pReg_ne (by decide : (2 : Fin 20) ≠ 6)]
  have hs3Reg14 : s3.reg (pReg 14) = stackFlag [(p, root, S)] := by simp [s3, stackFlag]
  have hs3Reg19 : s3.reg (pReg 19) = .nil := by
    simp [s3, s2, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
      pReg_ne (by decide : (19 : Fin 20) ≠ 1), pReg_ne (by decide : (19 : Fin 20) ≠ 6),
      pReg_ne (by decide : (19 : Fin 20) ≠ 2), r19]
  -- 3. loop
  obtain ⟨u, itemRows, itemAddrs, hloop, hheapU, hdisIP, hdisIF, hitemKeys, hitemsU, hu19⟩ :=
    collectLoop_runs (workUnits [(p, root, S)]) s3 le_rfl hheap3
      hdisS0_E hdisS0_P hdisS0_F hdisE_P hdisE_F hdisPF
      (by simp [stk0, rows_keys_insert_eq]) (by simp) htk hstk0 .nil
      hs3Reg1 hs3Reg2 hs3Reg14 hs3Reg19
  -- 4. copy pReg 2 -> pReg 0
  let t := u.put (pReg 0) (u.reg (pReg 2))
  have hcpEnd : (assign (.copy (pReg 2) (pReg 0)) : Script PageRegs 12).exec u = some t := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, t]
  have hrunEnd := ((assign (.copy (pReg 2) (pReg 0)) : Script PageRegs 12).sound (pReg 17) hcpEnd).1
  have hwhole := Routine.seq_runs (pReg 17) hrun1
    (Routine.seq_runs (pReg 17) hrunInit
      (Routine.seq_runs (pReg 17) hloop hrunEnd))
  have huSize : u.size ≤ s.size + pageDirUnits p + 1 := by
    have hdisI_PF : itemRows.Disjoint (pg ∪ frame) :=
      fun k ha hb => (Finmap.mem_union.mp hb).elim (hdisIP k ha) (hdisIF k ha)
    have huCard : u.size = itemRows.keys.card + (pg ∪ frame).keys.card := by
      change u.heap.keys.card = _
      rw [hheapU, rows_union_card hdisI_PF]
    have hitemsLen : itemRows.keys.card = (pageItems p).length := by
      rw [hitemKeys, List.toFinset_card_of_nodup hitemsU.nodup, hitemsU.length]
      simp [emitItems]
    have hdir := pageDirUnits_ge_items p
    have hsCard : s.size = (pg ∪ frame).keys.card := by change s.heap.keys.card = _; rw [hheap]
    omega
  have hdisI_PF : itemRows.Disjoint (pg ∪ frame) :=
    fun k ha hb => (Finmap.mem_union.mp hb).elim (hdisIP k ha) (hdisIF k ha)
  have hitemsT : ItemList12 childAddr tickets t.heap (pageItems p) (t.reg (pReg 0)) itemAddrs := by
    have hemit : emitItems [(p, root, S)] [] = pageItems p := by simp [emitItems]
    rw [hemit] at hitemsU
    simpa [t, Store.put] using hitemsU
  have hspine := ItemList12.of_itemRows_union (hheapU ▸ hitemsT) hitemKeys
  refine ⟨t, itemRows, itemAddrs, ?_, le_rfl, hheapU, hdisIP, hdisIF, hitemKeys, hitemsT, hspine,
    by simp [t, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 0), hu19]⟩
  have hwu : workUnits [(p, root, S)] = pageDirUnits p := by simp [workUnits]
  rw [hwu] at hwhole
  exact hwhole.mono (by simp [collectWork, Script.cost, ops, assign]; omega)
    (by rw [hs1Size, hs2Size, hs3Size]; omega)


/-- Read the item cell's child and endpoint-key pointers. -/
def makeTip12Read : Routine PageRegs 12 :=
  (ops [.read (pReg 0) 0 (pReg 3), .read (pReg 0) 1 (pReg 4),
    .read (pReg 0) 2 (pReg 5)]).code (pReg 17)

def makeTip12CloneLow : Routine PageRegs 12 :=
  cloneKey12 (pReg 4) (pReg 15) (pReg 6) (pReg 16)

def makeTip12CloneHigh : Routine PageRegs 12 :=
  cloneKey12 (pReg 5) (pReg 15) (pReg 7) (pReg 16)

def makeTip12AllocateNode : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 8))
    ((ops [.write (pReg 8) 2 (pReg 3), .write (pReg 8) 4 (pReg 6),
      .write (pReg 8) 5 (pReg 7), .write (pReg 8) 10 (pReg 15),
      .assignment (.copy (pReg 8) (pReg 15)),
      .assignment (.copy (pReg 8) (pReg 0))]).code (pReg 17))

def makeTip12 : Routine PageRegs 12 :=
  .seq (pReg 17) makeTip12Read
    (.seq (pReg 17) makeTip12CloneLow
      (.seq (pReg 17) makeTip12CloneHigh makeTip12AllocateNode))

/-- Read the four endpoint-key pointers from the child directory rows. -/
def makeFork12Read : Routine PageRegs 12 :=
  (ops [.read (pReg 0) 4 (pReg 2), .read (pReg 0) 5 (pReg 3),
    .read (pReg 1) 4 (pReg 4), .read (pReg 1) 5 (pReg 5)]).code (pReg 17)

def makeFork12CloneLow : Routine PageRegs 12 :=
  cloneKey12 (pReg 2) (pReg 15) (pReg 6) (pReg 16)

def makeFork12CloneHigh : Routine PageRegs 12 :=
  cloneKey12 (pReg 5) (pReg 15) (pReg 7) (pReg 16)

def makeFork12CloneA : Routine PageRegs 12 :=
  cloneKey12 (pReg 3) (pReg 15) (pReg 8) (pReg 16)

def makeFork12CloneB : Routine PageRegs 12 :=
  cloneKey12 (pReg 4) (pReg 15) (pReg 9) (pReg 16)

def makeFork12Separator : Routine PageRegs 12 :=
  (sepCode12 (pReg 8) (pReg 9) (pReg 10) (pReg 11) (pReg 12)
    (pReg 13) (pReg 14) (pReg 16)).code (pReg 17)

def makeFork12AllocateNode : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 12))
    ((ops [.write (pReg 12) 0 (pReg 10), .write (pReg 12) 1 (pReg 11),
      .write (pReg 12) 2 (pReg 0), .write (pReg 12) 3 (pReg 1),
      .write (pReg 12) 4 (pReg 6), .write (pReg 12) 5 (pReg 7),
      .write (pReg 12) 6 (pReg 8), .write (pReg 12) 7 (pReg 9),
      .write (pReg 12) 10 (pReg 15),
      .assignment (.copy (pReg 12) (pReg 15)),
      .assignment (.copy (pReg 12) (pReg 0))]).code (pReg 17))

def makeFork12 : Routine PageRegs 12 :=
  .seq (pReg 17) makeFork12Read
    (.seq (pReg 17) makeFork12CloneLow
      (.seq (pReg 17) makeFork12CloneHigh
        (.seq (pReg 17) makeFork12CloneA
          (.seq (pReg 17) makeFork12CloneB
            (.seq (pReg 17) makeFork12Separator makeFork12AllocateNode)))))

private theorem arena_spine_insert_fresh {pg : Rows 12} {g : ℕ} {newRow : Fin 12 → Word}
    {arenaList : List ℕ} (hpgKeys : pg.keys = arenaList.toFinset)
    (hsp : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hgNot : g ∉ pg) (h10 : newRow 10 = Arena.front arenaList .nil) :
    Arena.SpineAt (F := 10) 10 (pg.insert g newRow) (g :: arenaList) := by
  have htail : ∀ {xs : List ℕ}, (∀ x ∈ xs, x ∈ pg) →
      Arena.SpineAt (F := 10) 10 pg xs →
      Arena.SpineAt (F := 10) 10 (pg.insert g newRow) xs := by
    intro xs hmem h
    induction xs with
    | nil => trivial
    | cons a as ih =>
      obtain ⟨⟨r, lk, lnk⟩, rest⟩ := h
      have hne : a ≠ g := fun eq => hgNot (eq ▸ hmem a List.mem_cons_self)
      exact ⟨⟨r, by rw [Finmap.lookup_insert_of_ne _ hne]; exact lk, lnk⟩,
        ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) rest⟩
  exact ⟨⟨newRow, Finmap.lookup_insert .., h10⟩,
    htail (fun x hx => Finmap.mem_keys.mp (hpgKeys ▸ List.mem_toFinset.mpr hx)) hsp⟩

private theorem keyOwned12_of_copied {tickets h pg : Rows 12} {a g : ℕ} {k : RecordKeys.Key}
    {sRow : Fin 12 → Word} {w : Word}
    (hk : KeyOwned12 tickets h a k) (hlk : h.lookup a = some sRow) :
    KeyOwned12 tickets (pg.insert g (Function.update (copiedKeyRow sRow (fun _ => .nil)) 10 w)) g k := by
  obtain ⟨r0, rd0, h0, _, h4, h5, _, _, _, _, _, hrest⟩ := hk
  have : sRow = r0 := Option.some.inj (hlk.symm.trans rd0)
  subst this
  let nr := Function.update (copiedKeyRow sRow (fun _ => .nil)) 10 w
  refine ⟨nr, Finmap.lookup_insert .., by simp [nr, copiedKeyRow, h0],
    by simp [nr, copiedKeyRow], by simp [nr, copiedKeyRow, h4], by simp [nr, copiedKeyRow, h5],
    by simp [nr, copiedKeyRow], by simp [nr, copiedKeyRow], by simp [nr, copiedKeyRow],
    by simp [nr, copiedKeyRow], by simp [nr, copiedKeyRow], ?_⟩
  cases k with
  | zero | bottom | top => simp [nr, copiedKeyRow, hrest.1, hrest.2]
  | crossing x y _ =>
    obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
    exact ⟨pa, pb, by simp [nr, copiedKeyRow, r1], by simp [nr, copiedKeyRow, r2], hpa, hpb⟩

theorem cloneKey12_arena_runs {src dst : Fin 20}
    (hsd : src ≠ dst) (hs16 : src ≠ 16) (hd16 : dst ≠ 16) (hd15 : dst ≠ 15)
    {tickets pg frame : Rows 12} {a : ℕ} {k : RecordKeys.Key} {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = pg ∪ frame) (hdisPF : pg.Disjoint frame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hsrc : s.reg (pReg src) = .ptr a)
    (hk : KeyOwned12 tickets s.heap a k)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil) :
    ∃ (t : Store PageRegs 12) (pg' : Rows 12) (g : ℕ),
      (cloneKey12 (pReg src) (pReg 15) (pReg dst) (pReg 16)).Runs s t 27 (s.size + 1) ∧
      g ∉ pg ∧ g ∉ frame ∧ g ∉ arenaList ∧
      t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
      t.size = s.size + 1 ∧
      pg'.keys = (g :: arenaList).toFinset ∧ (g :: arenaList).Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' (g :: arenaList) ∧
      KeyOwned12 tickets pg' g k ∧
      (∀ x ∈ pg, pg'.lookup x = pg.lookup x) ∧
      (∀ x r, s.heap.lookup x = some r → t.heap.lookup x = some r) ∧
      t.reg (pReg dst) = .ptr g ∧
      t.reg (pReg 15) = Arena.front (g :: arenaList) .nil ∧
      (∀ r : Fin PageRegs, r ≠ pReg dst → r ≠ pReg 15 → r ≠ pReg 16 → t.reg r = s.reg r) := by
  have ⟨sRow, hlkS, _⟩ := hk
  obtain ⟨t, hrun, hfresh, htheap, htdst, ht15, htkeep⟩ :=
    cloneKey12_runs (pReg_ne hsd) (pReg_ne hs16) (pReg_ne hd16)
      (pReg_ne (Ne.symm hd15)) (pReg_ne (by decide : (15 : Fin 20) ≠ 16)) s hsrc hlkS
  let g := s.heap.keys.sup Nat.succ
  let newRow := Function.update (copiedKeyRow sRow (fun _ => .nil)) 10 (s.reg (pReg 15))
  let pg' := pg.insert g newRow
  have hgNotS : g ∉ s.heap := fun m => hfresh (Finmap.mem_keys.mpr m)
  have hgNotP : g ∉ pg := fun m => hgNotS (by rw [hheap, Finmap.mem_union]; exact .inl m)
  have hgNotF : g ∉ frame := fun m => hgNotS (by rw [hheap, Finmap.mem_union]; exact .inr m)
  have hgNotAr : g ∉ arenaList := fun m => hgNotP (Finmap.mem_keys.mp (hpgKeys ▸ List.mem_toFinset.mpr m))
  have hdis' : pg'.Disjoint frame := fun x hx hf =>
    (Finmap.mem_insert.mp hx).elim (fun eq => hgNotF (eq ▸ hf)) (fun hp => hdisPF x hp hf)
  have hheap' : t.heap = pg' ∪ frame := by
    apply Finmap.ext_lookup; intro x
    rw [htheap]
    change (s.heap.insert g newRow).lookup x = (pg' ∪ frame).lookup x
    by_cases hx : x = g
    · subst x
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hx, hheap]
      by_cases hxp : x ∈ pg
      · rw [Finmap.lookup_union_left hxp,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxp)),
          Finmap.lookup_insert_of_ne _ hx]
      · have hxp' : x ∉ pg' := fun m => (Finmap.mem_insert.mp m).elim hx hxp
        rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxp']
  have hsz : t.size = s.size + 1 := by
    change t.heap.keys.card = s.heap.keys.card + 1
    rw [htheap, rows_keys_insert_eq, Finset.card_insert_of_notMem hfresh]
  have hkeys' : pg'.keys = (g :: arenaList).toFinset := by
    rw [rows_keys_insert_eq, hpgKeys, List.toFinset_cons]
  have hsp' : Arena.SpineAt (F := 10) 10 pg' (g :: arenaList) :=
    arena_spine_insert_fresh hpgKeys hspAr hgNotP (by simp [newRow, r15])
  have hko : KeyOwned12 tickets pg' g k := keyOwned12_of_copied hk hlkS
  have hpgKeep : ∀ x ∈ pg, pg'.lookup x = pg.lookup x := fun x hx =>
    Finmap.lookup_insert_of_ne _ (fun eq => hgNotP (eq ▸ hx))
  have hsubH : ∀ x r, s.heap.lookup x = some r → t.heap.lookup x = some r := by
    intro x r hx
    have hne : x ≠ g := fun eq => hgNotS (eq ▸ Finmap.mem_of_lookup_eq_some hx)
    rw [htheap, Finmap.lookup_insert_of_ne _ hne]; exact hx
  exact ⟨t, pg', g, hrun, hgNotP, hgNotF, hgNotAr, hheap', hdis', hsz, hkeys',
    List.nodup_cons.mpr ⟨hgNotAr, hndAr⟩, hsp', hko, hpgKeep, hsubH, htdst, ht15, htkeep⟩

theorem keyOwned12_mono_sub {tickets h1 h2 : Rows 12} {a : ℕ} {k : RecordKeys.Key}
    (hk : KeyOwned12 tickets h1 a k) (hsub : ∀ x r, h1.lookup x = some r → h2.lookup x = some r) :
    KeyOwned12 tickets h2 a k := by
  obtain ⟨row, rd, rest⟩ := hk
  exact ⟨row, hsub a row rd, rest⟩

theorem makeTip12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    {e : RecordKeys.Item α} {itCell loSrc hiSrc : ℕ} {itRow : Fin 12 → Word}
    {arenaW : Word} {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = pg ∪ frame) (hdisPF : pg.Disjoint frame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hArW : arenaW = Arena.front arenaList .nil)
    (hlkIt : s.heap.lookup itCell = some itRow)
    (hit0 : itRow 0 = .ptr (childAddr e.data))
    (hit1 : itRow 1 = .ptr loSrc) (hit2 : itRow 2 = .ptr hiSrc)
    (hlo : KeyOwned12 tickets s.heap loSrc e.lo)
    (hhi : KeyOwned12 tickets s.heap hiSrc e.hi)
    (r0 : s.reg (pReg 0) = .ptr itCell)
    (r15 : s.reg (pReg 15) = arenaW)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' : Rows 12) (nd loA hiA : ℕ),
      makeTip12.Runs s t 90 (s.size + 3) ∧
      t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
      pg'.keys = (nd :: hiA :: loA :: arenaList).toFinset ∧
      (nd :: hiA :: loA :: arenaList).Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' (nd :: hiA :: loA :: arenaList) ∧
      PageTree childAddr tickets pg' (.tip e) nd {nd, loA, hiA} ∧
      Disjoint ({nd, loA, hiA} : Finset ℕ) arenaList.toFinset ∧
      (∀ k ∈ pg, pg'.lookup k = pg.lookup k) ∧
      t.reg (pReg 0) = .ptr nd ∧
      t.reg (pReg 15) = .ptr nd ∧
      t.reg (pReg 19) = .nil ∧
      t.reg (pReg 1) = s.reg (pReg 1) ∧
      t.reg (pReg 2) = s.reg (pReg 2) ∧
      t.reg (pReg 18) = s.reg (pReg 18) := by
  -- 1. makeTip12Read
  let s1 := ((s.put (pReg 3) (.ptr (childAddr e.data))).put (pReg 4) (.ptr loSrc)).put (pReg 5) (.ptr hiSrc)
  have hrRead : (ops [.read (pReg 0) 0 (pReg 3), .read (pReg 0) 1 (pReg 4),
      .read (pReg 0) 2 (pReg 5)] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, r0, hlkIt, hit0, hit1, hit2, s1, Store.put,
      pReg_ne (by decide : (0 : Fin 20) ≠ 3), pReg_ne (by decide : (0 : Fin 20) ≠ 4)]
  have hrunRead : makeTip12Read.Runs s s1 10 s.size :=
    ((ops [.read (pReg 0) 0 (pReg 3), .read (pReg 0) 1 (pReg 4),
      .read (pReg 0) 2 (pReg 5)] : Script PageRegs 12).sound (pReg 17) hrRead).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hs1Sz : s1.size = s.size := rfl
  have hs1Heap : s1.heap = pg ∪ frame := hheap
  have hs1R4 : s1.reg (pReg 4) = .ptr loSrc := by
    simp [s1, Store.put, pReg_ne (by decide : (4 : Fin 20) ≠ 5)]
  have hs1R5 : s1.reg (pReg 5) = .ptr hiSrc := by simp [s1, Store.put]
  have hs1R3 : s1.reg (pReg 3) = .ptr (childAddr e.data) := by
    simp [s1, Store.put, pReg_ne (by decide : (3 : Fin 20) ≠ 5), pReg_ne (by decide : (3 : Fin 20) ≠ 4)]
  have hs1R15 : s1.reg (pReg 15) = Arena.front arenaList .nil := by
    simp [s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 5),
      pReg_ne (by decide : (15 : Fin 20) ≠ 4), pReg_ne (by decide : (15 : Fin 20) ≠ 3), r15, hArW]
  have hs1R19 : s1.reg (pReg 19) = .nil := by
    simp [s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 5),
      pReg_ne (by decide : (19 : Fin 20) ≠ 4), pReg_ne (by decide : (19 : Fin 20) ≠ 3), r19]
  have hs1R1 : s1.reg (pReg 1) = s.reg (pReg 1) := by
    simp [s1, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 5),
      pReg_ne (by decide : (1 : Fin 20) ≠ 4), pReg_ne (by decide : (1 : Fin 20) ≠ 3)]
  have hs1R2 : s1.reg (pReg 2) = s.reg (pReg 2) := by
    simp [s1, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 5),
      pReg_ne (by decide : (2 : Fin 20) ≠ 4), pReg_ne (by decide : (2 : Fin 20) ≠ 3)]
  have hs1R18 : s1.reg (pReg 18) = s.reg (pReg 18) := by
    simp [s1, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 5),
      pReg_ne (by decide : (18 : Fin 20) ≠ 4), pReg_ne (by decide : (18 : Fin 20) ≠ 3)]
  -- 2. makeTip12CloneLow
  obtain ⟨s2, pg1, loA, hrunLo, hloNotP, _, hloNotAr, hheap2, hdis1, hs2Sz, hkeys1, hnd1, hsp1,
      hkoLo1, hpgKeep1, hsubH1, hs2R6, hs2R15, hs2Keep⟩ :=
    cloneKey12_arena_runs (src := 4) (dst := 6) (by decide) (by decide) (by decide) (by decide)
      s1 hs1Heap hdisPF hpgKeys hndAr hspAr hs1R4 hlo hs1R15
  have hs2R5 : s2.reg (pReg 5) = .ptr hiSrc := by
    rw [hs2Keep _ (pReg_ne (by decide : (5 : Fin 20) ≠ 6)) (pReg_ne (by decide : (5 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (5 : Fin 20) ≠ 16)), hs1R5]
  have hhi2 : KeyOwned12 tickets s2.heap hiSrc e.hi := keyOwned12_mono_sub hhi hsubH1
  -- 3. makeTip12CloneHigh
  obtain ⟨s3, pg2, hiA, hrunHi, hhiNotP1, _, hhiNotAr1, hheap3, hdis2, hs3Sz, hkeys2, hnd2, hsp2,
      hkoHi2, hpgKeep2, _, hs3R7, hs3R15, hs3Keep⟩ :=
    cloneKey12_arena_runs (src := 5) (dst := 7) (by decide) (by decide) (by decide) (by decide)
      s2 hheap2 hdis1 hkeys1 hnd1 hsp1 hs2R5 hhi2 hs2R15
  have hs3R3 : s3.reg (pReg 3) = .ptr (childAddr e.data) := by
    rw [hs3Keep _ (pReg_ne (by decide : (3 : Fin 20) ≠ 7)) (pReg_ne (by decide : (3 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (3 : Fin 20) ≠ 16)),
      hs2Keep _ (pReg_ne (by decide : (3 : Fin 20) ≠ 6)) (pReg_ne (by decide : (3 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (3 : Fin 20) ≠ 16)), hs1R3]
  have hs3R6 : s3.reg (pReg 6) = .ptr loA := by
    rw [hs3Keep _ (pReg_ne (by decide : (6 : Fin 20) ≠ 7)) (pReg_ne (by decide : (6 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (6 : Fin 20) ≠ 16)), hs2R6]
  have hs3R19 : s3.reg (pReg 19) = .nil := by
    rw [hs3Keep _ (pReg_ne (by decide : (19 : Fin 20) ≠ 7)) (pReg_ne (by decide : (19 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (19 : Fin 20) ≠ 16)),
      hs2Keep _ (pReg_ne (by decide : (19 : Fin 20) ≠ 6)) (pReg_ne (by decide : (19 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (19 : Fin 20) ≠ 16)), hs1R19]
  have hs3R1 : s3.reg (pReg 1) = s.reg (pReg 1) := by
    rw [hs3Keep _ (pReg_ne (by decide : (1 : Fin 20) ≠ 7)) (pReg_ne (by decide : (1 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (1 : Fin 20) ≠ 16)),
      hs2Keep _ (pReg_ne (by decide : (1 : Fin 20) ≠ 6)) (pReg_ne (by decide : (1 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (1 : Fin 20) ≠ 16)), hs1R1]
  have hs3R2 : s3.reg (pReg 2) = s.reg (pReg 2) := by
    rw [hs3Keep _ (pReg_ne (by decide : (2 : Fin 20) ≠ 7)) (pReg_ne (by decide : (2 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (2 : Fin 20) ≠ 16)),
      hs2Keep _ (pReg_ne (by decide : (2 : Fin 20) ≠ 6)) (pReg_ne (by decide : (2 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (2 : Fin 20) ≠ 16)), hs1R2]
  have hs3R18 : s3.reg (pReg 18) = s.reg (pReg 18) := by
    rw [hs3Keep _ (pReg_ne (by decide : (18 : Fin 20) ≠ 7)) (pReg_ne (by decide : (18 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (18 : Fin 20) ≠ 16)),
      hs2Keep _ (pReg_ne (by decide : (18 : Fin 20) ≠ 6)) (pReg_ne (by decide : (18 : Fin 20) ≠ 15))
      (pReg_ne (by decide : (18 : Fin 20) ≠ 16)), hs1R18]
  -- 4. makeTip12AllocateNode
  let nd := s3.heap.keys.sup Nat.succ
  have hndFresh : nd ∉ s3.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hndNot3 : nd ∉ s3.heap := fun m => hndFresh (Finmap.mem_keys.mpr m)
  have hndNotP2 : nd ∉ pg2 := fun m => hndNot3 (by rw [hheap3, Finmap.mem_union]; exact .inl m)
  have hndNotF : nd ∉ frame := fun m => hndNot3 (by rw [hheap3, Finmap.mem_union]; exact .inr m)
  have hndNotAr2 : nd ∉ hiA :: loA :: arenaList := fun m =>
    hndNotP2 (Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr m))
  have halloc := DCH.Unified.Barrier.allocReg_runs s3 (pReg 8)
  let s4 : Store PageRegs 12 := ⟨Function.update s3.reg (pReg 8) (.ptr nd), s3.heap.insert nd (fun _ => .nil)⟩
  let ndRow : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
      2 (.ptr (childAddr e.data))) 4 (.ptr loA)) 5 (.ptr hiA)) 10 (.ptr hiA)
  let t : Store PageRegs 12 :=
    ⟨Function.update (Function.update s4.reg (pReg 15) (.ptr nd)) (pReg 0) (.ptr nd),
      s3.heap.insert nd ndRow⟩
  have hs4R8 : s4.reg (pReg 8) = .ptr nd := by simp [s4]
  have hs4R3 : s4.reg (pReg 3) = .ptr (childAddr e.data) := by
    simp [s4, pReg_ne (by decide : (3 : Fin 20) ≠ 8), hs3R3]
  have hs4R6 : s4.reg (pReg 6) = .ptr loA := by
    simp [s4, pReg_ne (by decide : (6 : Fin 20) ≠ 8), hs3R6]
  have hs4R7 : s4.reg (pReg 7) = .ptr hiA := by
    simp [s4, pReg_ne (by decide : (7 : Fin 20) ≠ 8), hs3R7]
  have hs4R15 : s4.reg (pReg 15) = .ptr hiA := by
    simp [s4, pReg_ne (by decide : (15 : Fin 20) ≠ 8), hs3R15, Arena.front]
  have hh4 : s4.heap = s3.heap.insert nd (fun _ => .nil) := rfl
  have hwTip : (ops [.write (pReg 8) 2 (pReg 3), .write (pReg 8) 4 (pReg 6),
      .write (pReg 8) 5 (pReg 7), .write (pReg 8) 10 (pReg 15),
      .assignment (.copy (pReg 8) (pReg 15)),
      .assignment (.copy (pReg 8) (pReg 0))] : Script PageRegs 12).exec s4 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs4R8, hs4R3, hs4R6, hs4R7, hs4R15, hh4, Finmap.insert_insert, t, ndRow,
      pReg_ne (by decide : (8 : Fin 20) ≠ 15)]
  have hs4Sz : s4.size = s.size + 3 := by
    change (s3.heap.insert nd (fun _ => .nil)).keys.card = s.size + 3
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem hndFresh]
    change s3.size + 1 = s.size + 3; omega
  have hrunAlloc : makeTip12AllocateNode.Runs s3 t 15 (s.size + 3) :=
    (Routine.seq_runs (pReg 17) halloc
      ((ops [.write (pReg 8) 2 (pReg 3), .write (pReg 8) 4 (pReg 6),
        .write (pReg 8) 5 (pReg 7), .write (pReg 8) 10 (pReg 15),
        .assignment (.copy (pReg 8) (pReg 15)),
        .assignment (.copy (pReg 8) (pReg 0))] : Script PageRegs 12).sound (pReg 17) hwTip).1).mono
      (by simp [Script.cost, ops]) (by omega)
  have hrunAll : makeTip12.Runs s t 90 (s.size + 3) :=
    (Routine.seq_runs (pReg 17) hrunRead
      (Routine.seq_runs (pReg 17) hrunLo
        (Routine.seq_runs (pReg 17) hrunHi hrunAlloc))).mono (by omega) (by omega)
  let pg' := pg2.insert nd ndRow
  have hdis' : pg'.Disjoint frame := fun x hx hf =>
    (Finmap.mem_insert.mp hx).elim (fun eq => hndNotF (eq ▸ hf)) (fun hp => hdis2 x hp hf)
  have hheap' : t.heap = pg' ∪ frame := by
    change s3.heap.insert nd ndRow = _
    rw [hheap3]
    apply Finmap.ext_lookup; intro x
    by_cases hx : x = nd
    · subst hx
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hx]
      by_cases hxp : x ∈ pg2
      · rw [Finmap.lookup_union_left hxp,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxp)),
          Finmap.lookup_insert_of_ne _ hx]
      · have hxp' : x ∉ pg' := fun m => (Finmap.mem_insert.mp m).elim hx hxp
        rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxp']
  have hloNeHi : loA ≠ hiA := fun eq => hhiNotAr1 (eq ▸ List.mem_cons_self)
  have hndNeLo : nd ≠ loA := fun eq => hndNotAr2 (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hndNeHi : nd ≠ hiA := fun eq => hndNotAr2 (eq ▸ List.mem_cons_self)
  have hloIn1 : loA ∈ pg1 := Finmap.mem_keys.mp (hkeys1 ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hloIn2 : loA ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have hhiIn2 : hiA ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hkoLo' : KeyOwned12 tickets pg' loA e.lo :=
    (hkoLo1.mono (hpgKeep2 loA hloIn1)).mono (Finmap.lookup_insert_of_ne _ hndNeLo.symm)
  have hkoHi' : KeyOwned12 tickets pg' hiA e.hi :=
    hkoHi2.mono (Finmap.lookup_insert_of_ne _ hndNeHi.symm)
  have hpt : PageTree childAddr tickets pg' (.tip e) nd {nd, loA, hiA} :=
    .tip ndRow (Finmap.lookup_insert ..)
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      hkoLo' hkoHi' hloNeHi hndNeLo hndNeHi
  have hdisNew : Disjoint ({nd, loA, hiA} : Finset ℕ) arenaList.toFinset := by
    rw [Finset.disjoint_left]; intro x hx ha
    have har := List.mem_toFinset.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hndNotAr2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ har))
    · exact hloNotAr har
    · exact hhiNotAr1 (List.mem_cons_of_mem _ har)
  have hpgKeep : ∀ k ∈ pg, pg'.lookup k = pg.lookup k := by
    intro k hk
    have hkAr : k ∈ arenaList := List.mem_toFinset.mp (hpgKeys ▸ Finmap.mem_keys.mpr hk)
    have hk1 : k ∈ pg1 := Finmap.mem_keys.mp (hkeys1 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hkAr))
    have hk2 : k ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hkAr)))
    have hkne : k ≠ nd := fun eq => hndNotP2 (eq ▸ hk2)
    rw [Finmap.lookup_insert_of_ne _ hkne, hpgKeep2 k hk1, hpgKeep1 k hk]
  exact ⟨t, pg', nd, loA, hiA, hrunAll, hheap', hdis',
    by rw [rows_keys_insert_eq, hkeys2]; simp [List.toFinset_cons],
    List.nodup_cons.mpr ⟨hndNotAr2, hnd2⟩,
    arena_spine_insert_fresh hkeys2 hsp2 hndNotP2 (by simp [ndRow, Arena.front]),
    hpt, hdisNew, hpgKeep,
    by simp [t], by simp [t, pReg_ne (by decide : (15 : Fin 20) ≠ 0)],
    by simp [t, s4, pReg_ne (by decide : (19 : Fin 20) ≠ 0), pReg_ne (by decide : (19 : Fin 20) ≠ 15),
      pReg_ne (by decide : (19 : Fin 20) ≠ 8), hs3R19],
    by simp [t, s4, pReg_ne (by decide : (1 : Fin 20) ≠ 0), pReg_ne (by decide : (1 : Fin 20) ≠ 15),
      pReg_ne (by decide : (1 : Fin 20) ≠ 8), hs3R1],
    by simp [t, s4, pReg_ne (by decide : (2 : Fin 20) ≠ 0), pReg_ne (by decide : (2 : Fin 20) ≠ 15),
      pReg_ne (by decide : (2 : Fin 20) ≠ 8), hs3R2],
    by simp [t, s4, pReg_ne (by decide : (18 : Fin 20) ≠ 0), pReg_ne (by decide : (18 : Fin 20) ≠ 15),
      pReg_ne (by decide : (18 : Fin 20) ≠ 8), hs3R18]⟩

theorem makeFork12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    {l r : RecordKeys.Page α} {lNd rNd : ℕ} {lSet rSet : Finset ℕ}
    {arenaW : Word} {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = pg ∪ frame) (hdisPF : pg.Disjoint frame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hArW : arenaW = Arena.front arenaList .nil)
    (htk : ∀ i row, tickets.lookup i = some row → (pg ∪ frame).lookup i = some row)
    (hl : PageTree childAddr tickets pg l lNd lSet)
    (hr : PageTree childAddr tickets pg r rNd rSet)
    (hdisLR : Disjoint lSet rSet)
    (hlSub : lSet ⊆ pg.keys) (hrSub : rSet ⊆ pg.keys)
    (r0 : s.reg (pReg 0) = .ptr lNd)
    (r1 : s.reg (pReg 1) = .ptr rNd)
    (r15 : s.reg (pReg 15) = arenaW)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' : Rows 12) (nd loA hiA aA bA : ℕ),
      makeFork12.Runs s t 220 (s.size + 5) ∧
      t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
      pg'.keys = (nd :: bA :: aA :: hiA :: loA :: arenaList).toFinset ∧
      (nd :: bA :: aA :: hiA :: loA :: arenaList).Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' (nd :: bA :: aA :: hiA :: loA :: arenaList) ∧
      PageTree childAddr tickets pg' (.fork l.low r.high l.high r.low l r) nd
        ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)) ∧
      Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) arenaList.toFinset ∧
      (∀ k ∈ pg, pg'.lookup k = pg.lookup k) ∧
      t.reg (pReg 0) = .ptr nd ∧
      t.reg (pReg 15) = .ptr nd ∧
      t.reg (pReg 18) = s.reg (pReg 18) ∧
      t.reg (pReg 19) = .nil := by
  obtain ⟨lRow, lLo, lHi, hlkL, hl4, hl5, _, _, hkoLLo, hkoLHi⟩ := hl.extrema
  obtain ⟨rRow, rLo, rHi, hlkR, hr4, hr5, _, _, hkoRLo, hkoRHi⟩ := hr.extrema
  have hlkL_full : s.heap.lookup lNd = some lRow := by rw [hheap]; exact lookup_union_left hlkL
  have hlkR_full : s.heap.lookup rNd = some rRow := by rw [hheap]; exact lookup_union_left hlkR
  have hpgSubS : ∀ x row, pg.lookup x = some row → s.heap.lookup x = some row := by
    intro x row hx; rw [hheap]; exact lookup_union_left hx
  -- 1. makeFork12Read
  let s1 := (((s.put (pReg 2) (.ptr lLo)).put (pReg 3) (.ptr lHi)).put (pReg 4) (.ptr rLo)).put (pReg 5) (.ptr rHi)
  have hrRead : (ops [.read (pReg 0) 4 (pReg 2), .read (pReg 0) 5 (pReg 3),
      .read (pReg 1) 4 (pReg 4), .read (pReg 1) 5 (pReg 5)] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, r0, r1, hlkL_full, hlkR_full, hl4, hl5, hr4, hr5, s1, Store.put,
      pReg_ne (by decide : (0 : Fin 20) ≠ 2), pReg_ne (by decide : (1 : Fin 20) ≠ 2),
      pReg_ne (by decide : (1 : Fin 20) ≠ 3), pReg_ne (by decide : (1 : Fin 20) ≠ 4)]
  have hrunRead : makeFork12Read.Runs s s1 12 s.size :=
    ((ops [.read (pReg 0) 4 (pReg 2), .read (pReg 0) 5 (pReg 3),
      .read (pReg 1) 4 (pReg 4), .read (pReg 1) 5 (pReg 5)] : Script PageRegs 12).sound (pReg 17) hrRead).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hs1Sz : s1.size = s.size := rfl
  have hs1Heap : s1.heap = pg ∪ frame := hheap
  have hs1R0 : s1.reg (pReg 0) = .ptr lNd := by
    simp [s1, Store.put, pReg_ne (by decide : (0 : Fin 20) ≠ 5), pReg_ne (by decide : (0 : Fin 20) ≠ 4),
      pReg_ne (by decide : (0 : Fin 20) ≠ 3), pReg_ne (by decide : (0 : Fin 20) ≠ 2), r0]
  have hs1R1 : s1.reg (pReg 1) = .ptr rNd := by
    simp [s1, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 5), pReg_ne (by decide : (1 : Fin 20) ≠ 4),
      pReg_ne (by decide : (1 : Fin 20) ≠ 3), pReg_ne (by decide : (1 : Fin 20) ≠ 2), r1]
  have hs1R2 : s1.reg (pReg 2) = .ptr lLo := by
    simp [s1, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 5),
      pReg_ne (by decide : (2 : Fin 20) ≠ 4), pReg_ne (by decide : (2 : Fin 20) ≠ 3)]
  have hs1R3 : s1.reg (pReg 3) = .ptr lHi := by
    simp [s1, Store.put, pReg_ne (by decide : (3 : Fin 20) ≠ 5), pReg_ne (by decide : (3 : Fin 20) ≠ 4)]
  have hs1R4 : s1.reg (pReg 4) = .ptr rLo := by
    simp [s1, Store.put, pReg_ne (by decide : (4 : Fin 20) ≠ 5)]
  have hs1R5 : s1.reg (pReg 5) = .ptr rHi := by simp [s1, Store.put]
  have hs1R15 : s1.reg (pReg 15) = Arena.front arenaList .nil := by
    simp [s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 5), pReg_ne (by decide : (15 : Fin 20) ≠ 4),
      pReg_ne (by decide : (15 : Fin 20) ≠ 3), pReg_ne (by decide : (15 : Fin 20) ≠ 2), r15, hArW]
  have hs1R19 : s1.reg (pReg 19) = .nil := by
    simp [s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 5), pReg_ne (by decide : (19 : Fin 20) ≠ 4),
      pReg_ne (by decide : (19 : Fin 20) ≠ 3), pReg_ne (by decide : (19 : Fin 20) ≠ 2), r19]
  have hs1R18 : s1.reg (pReg 18) = s.reg (pReg 18) := by
    simp [s1, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 5), pReg_ne (by decide : (18 : Fin 20) ≠ 4),
      pReg_ne (by decide : (18 : Fin 20) ≠ 3), pReg_ne (by decide : (18 : Fin 20) ≠ 2)]
  -- 2. Clone 4 keys: loA (pReg 6), hiA (pReg 7), aA (pReg 8), bA (pReg 9)
  obtain ⟨s2, pg1, loA, hrunLo, _, _, hloNotAr, hheap2, hdis1, hs2Sz, hkeys1, hnd1, hsp1,
      hkoLo1, hpgKeep1, hsubH1, hs2R6, hs2R15, hs2Keep⟩ :=
    cloneKey12_arena_runs (src := 2) (dst := 6) (by decide) (by decide) (by decide) (by decide)
      s1 hs1Heap hdisPF hpgKeys hndAr hspAr hs1R2 (keyOwned12_mono_sub hkoLLo hpgSubS) hs1R15
  have hkeep12 : ∀ j : Fin 20, j ≠ 6 → j ≠ 15 → j ≠ 16 → s2.reg (pReg j) = s1.reg (pReg j) :=
    fun j h1 h2 h3 => hs2Keep _ (pReg_ne h1) (pReg_ne h2) (pReg_ne h3)
  obtain ⟨s3, pg2, hiA, hrunHi, _, _, hhiNotAr1, hheap3, hdis2, hs3Sz, hkeys2, hnd2, hsp2,
      hkoHi2, hpgKeep2, hsubH2, hs3R7, hs3R15, hs3Keep⟩ :=
    cloneKey12_arena_runs (src := 5) (dst := 7) (by decide) (by decide) (by decide) (by decide)
      s2 hheap2 hdis1 hkeys1 hnd1 hsp1
      (by rw [hkeep12 5 (by decide) (by decide) (by decide), hs1R5])
      (keyOwned12_mono_sub (keyOwned12_mono_sub hkoRHi hpgSubS) hsubH1) hs2R15
  have hkeep23 : ∀ j : Fin 20, j ≠ 7 → j ≠ 15 → j ≠ 16 → s3.reg (pReg j) = s2.reg (pReg j) :=
    fun j h1 h2 h3 => hs3Keep _ (pReg_ne h1) (pReg_ne h2) (pReg_ne h3)
  obtain ⟨s4, pg3, aA, hrunA, _, _, haNotAr2, hheap4, hdis3, hs4Sz, hkeys3, hnd3, hsp3,
      hkoA3, hpgKeep3, hsubH3, hs4R8, hs4R15, hs4Keep⟩ :=
    cloneKey12_arena_runs (src := 3) (dst := 8) (by decide) (by decide) (by decide) (by decide)
      s3 hheap3 hdis2 hkeys2 hnd2 hsp2
      (by rw [hkeep23 3 (by decide) (by decide) (by decide), hkeep12 3 (by decide) (by decide) (by decide), hs1R3])
      (keyOwned12_mono_sub (keyOwned12_mono_sub (keyOwned12_mono_sub hkoLHi hpgSubS) hsubH1) hsubH2) hs3R15
  have hkeep34 : ∀ j : Fin 20, j ≠ 8 → j ≠ 15 → j ≠ 16 → s4.reg (pReg j) = s3.reg (pReg j) :=
    fun j h1 h2 h3 => hs4Keep _ (pReg_ne h1) (pReg_ne h2) (pReg_ne h3)
  obtain ⟨s5, pg4, bA, hrunB, _, _, hbNotAr3, hheap5, hdis4, hs5Sz, hkeys4, hnd4, hsp4,
      hkoB4, hpgKeep4, hsubH4, hs5R9, hs5R15, hs5Keep⟩ :=
    cloneKey12_arena_runs (src := 4) (dst := 9) (by decide) (by decide) (by decide) (by decide)
      s4 hheap4 hdis3 hkeys3 hnd3 hsp3
      (by rw [hkeep34 4 (by decide) (by decide) (by decide), hkeep23 4 (by decide) (by decide) (by decide),
        hkeep12 4 (by decide) (by decide) (by decide), hs1R4])
      (keyOwned12_mono_sub (keyOwned12_mono_sub (keyOwned12_mono_sub (keyOwned12_mono_sub hkoRLo hpgSubS) hsubH1) hsubH2) hsubH3) hs4R15
  have hkeep45 : ∀ j : Fin 20, j ≠ 9 → j ≠ 15 → j ≠ 16 → s5.reg (pReg j) = s4.reg (pReg j) :=
    fun j h1 h2 h3 => hs5Keep _ (pReg_ne h1) (pReg_ne h2) (pReg_ne h3)
  have hsubAll5 : ∀ x row, (pg ∪ frame).lookup x = some row → s5.heap.lookup x = some row := fun x row hx =>
    hsubH4 x row (hsubH3 x row (hsubH2 x row (hsubH1 x row (by rw [hs1Heap]; exact hx))))
  have htk5 : ∀ x row, tickets.lookup x = some row → s5.heap.lookup x = some row :=
    fun x row hx => hsubAll5 x row (htk x row hx)
  have hpg4Sub5 : ∀ x row, pg4.lookup x = some row → s5.heap.lookup x = some row := by
    intro x row hx; rw [hheap5]; exact lookup_union_left hx
  have haIn3 : aA ∈ pg3 := Finmap.mem_keys.mp (hkeys3 ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hkoA4 : KeyOwned12 tickets pg4 aA l.high := hkoA3.mono (hpgKeep4 aA haIn3)
  have hka5 : KeyAt12 s5.heap aA l.high := hkoA4.toKeyAt12 hpg4Sub5 htk5
  have hkb5 : KeyAt12 s5.heap bA r.low := hkoB4.toKeyAt12 hpg4Sub5 htk5
  have hs5R8 : s5.reg (pReg 8) = .ptr aA := by
    rw [hkeep45 8 (by decide) (by decide) (by decide), hs4R8]
  -- 3. makeFork12Separator
  have hsepDist : [pReg 8, pReg 9, pReg 10, pReg 11, pReg 12, pReg 13, pReg 14, pReg 16].Nodup := by
    simp [List.nodup_cons, pReg_ne (by decide : (8 : Fin 20) ≠ 9),
      pReg_ne (by decide : (8 : Fin 20) ≠ 10), pReg_ne (by decide : (8 : Fin 20) ≠ 11),
      pReg_ne (by decide : (8 : Fin 20) ≠ 12), pReg_ne (by decide : (8 : Fin 20) ≠ 13),
      pReg_ne (by decide : (8 : Fin 20) ≠ 14), pReg_ne (by decide : (8 : Fin 20) ≠ 16),
      pReg_ne (by decide : (9 : Fin 20) ≠ 10), pReg_ne (by decide : (9 : Fin 20) ≠ 11),
      pReg_ne (by decide : (9 : Fin 20) ≠ 12), pReg_ne (by decide : (9 : Fin 20) ≠ 13),
      pReg_ne (by decide : (9 : Fin 20) ≠ 14), pReg_ne (by decide : (9 : Fin 20) ≠ 16),
      pReg_ne (by decide : (10 : Fin 20) ≠ 11), pReg_ne (by decide : (10 : Fin 20) ≠ 12),
      pReg_ne (by decide : (10 : Fin 20) ≠ 13), pReg_ne (by decide : (10 : Fin 20) ≠ 14),
      pReg_ne (by decide : (10 : Fin 20) ≠ 16), pReg_ne (by decide : (11 : Fin 20) ≠ 12),
      pReg_ne (by decide : (11 : Fin 20) ≠ 13), pReg_ne (by decide : (11 : Fin 20) ≠ 14),
      pReg_ne (by decide : (11 : Fin 20) ≠ 16), pReg_ne (by decide : (12 : Fin 20) ≠ 13),
      pReg_ne (by decide : (12 : Fin 20) ≠ 14), pReg_ne (by decide : (12 : Fin 20) ≠ 16),
      pReg_ne (by decide : (13 : Fin 20) ≠ 14), pReg_ne (by decide : (13 : Fin 20) ≠ 16),
      pReg_ne (by decide : (14 : Fin 20) ≠ 16)]
  obtain ⟨s6, hsepExec, hs6Heap, hs6R10, hs6R11, hs6Keep⟩ :=
    sepCode12_exec hsepDist s5 hka5 hkb5 hs5R8 hs5R9
  have hrunSep : makeFork12Separator.Runs s5 s6 40 (s.size + 4) :=
    ((sepCode12 (pReg 8) (pReg 9) (pReg 10) (pReg 11) (pReg 12) (pReg 13) (pReg 14) (pReg 16)).sound
      (pReg 17) hsepExec).1.mono (sepCode12_cost ..) (by omega)
  have hs6Sz : s6.size = s.size + 4 := by
    change s6.heap.keys.card = s.size + 4; rw [hs6Heap]; change s5.size = s.size + 4; omega
  have hkeep56 : ∀ j : Fin 20, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 16 →
      s6.reg (pReg j) = s5.reg (pReg j) :=
    fun j h0 h1 h2 h3 h4 h5 => hs6Keep _ (pReg_ne h0) (pReg_ne h1) (pReg_ne h2) (pReg_ne h3) (pReg_ne h4) (pReg_ne h5)
  have hs6R0 : s6.reg (pReg 0) = .ptr lNd := by
    rw [hkeep56 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 0 (by decide) (by decide) (by decide), hkeep34 0 (by decide) (by decide) (by decide),
      hkeep23 0 (by decide) (by decide) (by decide), hkeep12 0 (by decide) (by decide) (by decide), hs1R0]
  have hs6R1 : s6.reg (pReg 1) = .ptr rNd := by
    rw [hkeep56 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 1 (by decide) (by decide) (by decide), hkeep34 1 (by decide) (by decide) (by decide),
      hkeep23 1 (by decide) (by decide) (by decide), hkeep12 1 (by decide) (by decide) (by decide), hs1R1]
  have hs6R6 : s6.reg (pReg 6) = .ptr loA := by
    rw [hkeep56 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 6 (by decide) (by decide) (by decide), hkeep34 6 (by decide) (by decide) (by decide),
      hkeep23 6 (by decide) (by decide) (by decide), hs2R6]
  have hs6R7 : s6.reg (pReg 7) = .ptr hiA := by
    rw [hkeep56 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 7 (by decide) (by decide) (by decide), hkeep34 7 (by decide) (by decide) (by decide), hs3R7]
  have hs6R8 : s6.reg (pReg 8) = .ptr aA := by
    rw [hkeep56 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5R8]
  have hs6R9 : s6.reg (pReg 9) = .ptr bA := by
    rw [hkeep56 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5R9]
  have hs6R15 : s6.reg (pReg 15) = .ptr bA := by
    rw [hkeep56 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5R15]; rfl
  have hs6R19 : s6.reg (pReg 19) = .nil := by
    rw [hkeep56 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 19 (by decide) (by decide) (by decide), hkeep34 19 (by decide) (by decide) (by decide),
      hkeep23 19 (by decide) (by decide) (by decide), hkeep12 19 (by decide) (by decide) (by decide), hs1R19]
  have hs6R18 : s6.reg (pReg 18) = s.reg (pReg 18) := by
    rw [hkeep56 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep45 18 (by decide) (by decide) (by decide), hkeep34 18 (by decide) (by decide) (by decide),
      hkeep23 18 (by decide) (by decide) (by decide), hkeep12 18 (by decide) (by decide) (by decide), hs1R18]
  -- 4. makeFork12AllocateNode
  let nd := s6.heap.keys.sup Nat.succ
  have hndFresh : nd ∉ s6.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hndNot6 : nd ∉ s6.heap := fun m => hndFresh (Finmap.mem_keys.mpr m)
  have hheap6 : s6.heap = pg4 ∪ frame := hs6Heap.trans hheap5
  have hndNotP4 : nd ∉ pg4 := fun m => hndNot6 (by rw [hheap6, Finmap.mem_union]; exact .inl m)
  have hndNotF : nd ∉ frame := fun m => hndNot6 (by rw [hheap6, Finmap.mem_union]; exact .inr m)
  have hndNotAr4 : nd ∉ bA :: aA :: hiA :: loA :: arenaList := fun m =>
    hndNotP4 (Finmap.mem_keys.mp (hkeys4 ▸ List.mem_toFinset.mpr m))
  have halloc := DCH.Unified.Barrier.allocReg_runs s6 (pReg 12)
  let s7 : Store PageRegs 12 := ⟨Function.update s6.reg (pReg 12) (.ptr nd), s6.heap.insert nd (fun _ => .nil)⟩
  let ndRow : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
        0 (.scalar (QueryPageMachine.separator l.high r.low).num))
        1 (.scalar (QueryPageMachine.separator l.high r.low).den))
        2 (.ptr lNd)) 3 (.ptr rNd)) 4 (.ptr loA)) 5 (.ptr hiA)) 6 (.ptr aA)) 7 (.ptr bA)) 10 (.ptr bA)
  let t : Store PageRegs 12 :=
    ⟨Function.update (Function.update s7.reg (pReg 15) (.ptr nd)) (pReg 0) (.ptr nd),
      s6.heap.insert nd ndRow⟩
  have hs7R12 : s7.reg (pReg 12) = .ptr nd := by simp [s7]
  have hs7R10 : s7.reg (pReg 10) = .scalar (QueryPageMachine.separator l.high r.low).num := by
    simp [s7, pReg_ne (by decide : (10 : Fin 20) ≠ 12), hs6R10]
  have hs7R11 : s7.reg (pReg 11) = .scalar (QueryPageMachine.separator l.high r.low).den := by
    simp [s7, pReg_ne (by decide : (11 : Fin 20) ≠ 12), hs6R11]
  have hs7R0 : s7.reg (pReg 0) = .ptr lNd := by simp [s7, pReg_ne (by decide : (0 : Fin 20) ≠ 12), hs6R0]
  have hs7R1 : s7.reg (pReg 1) = .ptr rNd := by simp [s7, pReg_ne (by decide : (1 : Fin 20) ≠ 12), hs6R1]
  have hs7R6 : s7.reg (pReg 6) = .ptr loA := by simp [s7, pReg_ne (by decide : (6 : Fin 20) ≠ 12), hs6R6]
  have hs7R7 : s7.reg (pReg 7) = .ptr hiA := by simp [s7, pReg_ne (by decide : (7 : Fin 20) ≠ 12), hs6R7]
  have hs7R8 : s7.reg (pReg 8) = .ptr aA := by simp [s7, pReg_ne (by decide : (8 : Fin 20) ≠ 12), hs6R8]
  have hs7R9 : s7.reg (pReg 9) = .ptr bA := by simp [s7, pReg_ne (by decide : (9 : Fin 20) ≠ 12), hs6R9]
  have hs7R15 : s7.reg (pReg 15) = .ptr bA := by simp [s7, pReg_ne (by decide : (15 : Fin 20) ≠ 12), hs6R15]
  have hh7 : s7.heap = s6.heap.insert nd (fun _ => .nil) := rfl
  have hwFork : (ops [.write (pReg 12) 0 (pReg 10), .write (pReg 12) 1 (pReg 11),
      .write (pReg 12) 2 (pReg 0), .write (pReg 12) 3 (pReg 1),
      .write (pReg 12) 4 (pReg 6), .write (pReg 12) 5 (pReg 7),
      .write (pReg 12) 6 (pReg 8), .write (pReg 12) 7 (pReg 9),
      .write (pReg 12) 10 (pReg 15),
      .assignment (.copy (pReg 12) (pReg 15)),
      .assignment (.copy (pReg 12) (pReg 0))] : Script PageRegs 12).exec s7 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs7R12, hs7R10, hs7R11, hs7R0, hs7R1, hs7R6, hs7R7, hs7R8, hs7R9, hs7R15, hh7,
      Finmap.insert_insert, t, ndRow, pReg_ne (by decide : (12 : Fin 20) ≠ 15)]
  have hs7Sz : s7.size = s.size + 5 := by
    change (s6.heap.insert nd (fun _ => .nil)).keys.card = s.size + 5
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem hndFresh]
    change s6.size + 1 = s.size + 5; omega
  have hrunAlloc : makeFork12AllocateNode.Runs s6 t 30 (s.size + 5) :=
    (Routine.seq_runs (pReg 17) halloc
      ((ops [.write (pReg 12) 0 (pReg 10), .write (pReg 12) 1 (pReg 11),
        .write (pReg 12) 2 (pReg 0), .write (pReg 12) 3 (pReg 1),
        .write (pReg 12) 4 (pReg 6), .write (pReg 12) 5 (pReg 7),
        .write (pReg 12) 6 (pReg 8), .write (pReg 12) 7 (pReg 9),
        .write (pReg 12) 10 (pReg 15),
        .assignment (.copy (pReg 12) (pReg 15)),
        .assignment (.copy (pReg 12) (pReg 0))] : Script PageRegs 12).sound (pReg 17) hwFork).1).mono
      (by simp [Script.cost, ops]) (by omega)
  have hrunAll : makeFork12.Runs s t 220 (s.size + 5) :=
    (Routine.seq_runs (pReg 17) hrunRead
      (Routine.seq_runs (pReg 17) hrunLo
        (Routine.seq_runs (pReg 17) hrunHi
          (Routine.seq_runs (pReg 17) hrunA
            (Routine.seq_runs (pReg 17) hrunB
              (Routine.seq_runs (pReg 17) hrunSep hrunAlloc)))))).mono (by omega) (by omega)
  -- Heap & PageTree postconditions
  let pg' := pg4.insert nd ndRow
  have hdis' : pg'.Disjoint frame := fun x hx hf =>
    (Finmap.mem_insert.mp hx).elim (fun eq => hndNotF (eq ▸ hf)) (fun hp => hdis4 x hp hf)
  have hheap' : t.heap = pg' ∪ frame := by
    change s6.heap.insert nd ndRow = _
    rw [hheap6]
    apply Finmap.ext_lookup; intro x
    by_cases hx : x = nd
    · subst x
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hx]
      by_cases hxp : x ∈ pg4
      · rw [Finmap.lookup_union_left hxp,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxp)),
          Finmap.lookup_insert_of_ne _ hx]
      · have hxp' : x ∉ pg' := fun m => (Finmap.mem_insert.mp m).elim hx hxp
        rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxp']
  have hpgKeep : ∀ k ∈ pg, pg'.lookup k = pg.lookup k := by
    intro k hk
    have hkAr : k ∈ arenaList := List.mem_toFinset.mp (hpgKeys ▸ Finmap.mem_keys.mpr hk)
    have hk1 : k ∈ pg1 := Finmap.mem_keys.mp (hkeys1 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hkAr))
    have hk2 : k ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hkAr)))
    have hk3 : k ∈ pg3 := Finmap.mem_keys.mp (hkeys3 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hkAr))))
    have hk4 : k ∈ pg4 := Finmap.mem_keys.mp (hkeys4 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hkAr)))))
    have hkne : k ≠ nd := fun eq => hndNotP4 (eq ▸ hk4)
    rw [Finmap.lookup_insert_of_ne _ hkne, hpgKeep4 k hk3, hpgKeep3 k hk2, hpgKeep2 k hk1, hpgKeep1 k hk]
  have hnd5 : (nd :: bA :: aA :: hiA :: loA :: arenaList).Nodup := List.nodup_cons.mpr ⟨hndNotAr4, hnd4⟩
  have hdisNew : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) arenaList.toFinset := by
    rw [Finset.disjoint_left]; intro x hx ha
    have har := List.mem_toFinset.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hndNotAr4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ har))))
    · exact hloNotAr har
    · exact hhiNotAr1 (List.mem_cons_of_mem _ har)
    · exact haNotAr2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ har))
    · exact hbNotAr3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ har)))
  have hcard5 : ({nd, loA, hiA, aA, bA} : Finset ℕ).card = 5 := by
    have h1 := List.nodup_cons.mp hnd5
    have h2 := List.nodup_cons.mp h1.2
    have h3 := List.nodup_cons.mp h2.2
    have h4 := List.nodup_cons.mp h3.2
    have h1n : nd ∉ ({loA, hiA, aA, bA} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => h1.1 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
        fun e => h1.1 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        fun e => h1.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        fun e => h1.1 (e ▸ List.mem_cons_self)⟩
    have h2n : loA ∉ ({hiA, aA, bA} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => h4.1 (e ▸ List.mem_cons_self),
        fun e => h3.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        fun e => h2.1 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    have h3n : hiA ∉ ({aA, bA} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => h3.1 (e ▸ List.mem_cons_self),
        fun e => h2.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have h4n : aA ∉ ({bA} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact fun e => h2.1 (e ▸ List.mem_cons_self)
    rw [Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem h2n,
      Finset.card_insert_of_notMem h3n, Finset.card_insert_of_notMem h4n, Finset.card_singleton]
  have hdisTop : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ rSet) :=
    hdisNew.mono_right (Finset.union_subset (hlSub.trans (by rw [hpgKeys])) (hrSub.trans (by rw [hpgKeys])))
  have hloIn1 : loA ∈ pg1 := Finmap.mem_keys.mp (hkeys1 ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hloIn2 : loA ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have hloIn3 : loA ∈ pg3 := Finmap.mem_keys.mp (hkeys3 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hhiIn2 : hiA ∈ pg2 := Finmap.mem_keys.mp (hkeys2 ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hhiIn3 : hiA ∈ pg3 := Finmap.mem_keys.mp (hkeys3 ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have hneLo : loA ≠ nd := fun eq => hndNotAr4 (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hneHi : hiA ≠ nd := fun eq => hndNotAr4 (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hneA : aA ≠ nd := fun eq => hndNotAr4 (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hneB : bA ≠ nd := fun eq => hndNotAr4 (eq ▸ List.mem_cons_self)
  have hkoLo' : KeyOwned12 tickets pg' loA l.low :=
    (((hkoLo1.mono (hpgKeep2 loA hloIn1)).mono (hpgKeep3 loA hloIn2)).mono (hpgKeep4 loA hloIn3)).mono
      (Finmap.lookup_insert_of_ne _ hneLo)
  have hkoHi' : KeyOwned12 tickets pg' hiA r.high :=
    ((hkoHi2.mono (hpgKeep3 hiA hhiIn2)).mono (hpgKeep4 hiA hhiIn3)).mono (Finmap.lookup_insert_of_ne _ hneHi)
  have hkoA' : KeyOwned12 tickets pg' aA l.high := hkoA4.mono (Finmap.lookup_insert_of_ne _ hneA)
  have hkoB' : KeyOwned12 tickets pg' bA r.low := hkoB4.mono (Finmap.lookup_insert_of_ne _ hneB)
  have hl' : PageTree childAddr tickets pg' l lNd lSet :=
    hl.mono (fun x hx => hpgKeep x (Finmap.mem_keys.mp (hlSub hx)))
  have hr' : PageTree childAddr tickets pg' r rNd rSet :=
    hr.mono (fun x hx => hpgKeep x (Finmap.mem_keys.mp (hrSub hx)))
  have hpt : PageTree childAddr tickets pg' (.fork l.low r.high l.high r.low l r) nd
      ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)) :=
    .fork ndRow (Finmap.lookup_insert ..)
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      (by simp [ndRow]) (by simp [ndRow]) (by simp [ndRow])
      hkoLo' hkoHi' hkoA' hkoB' hl' hr' hdisLR hcard5 hdisTop
  exact ⟨t, pg', nd, loA, hiA, aA, bA, hrunAll, hheap', hdis',
    by rw [rows_keys_insert_eq, hkeys4]; simp [List.toFinset_cons], hnd5,
    arena_spine_insert_fresh hkeys4 hsp4 hndNotP4 (by simp [ndRow, Arena.front]),
    hpt, hdisNew, hpgKeep,
    by simp [t], by simp [t, pReg_ne (by decide : (15 : Fin 20) ≠ 0)],
    by simp [t, s7, pReg_ne (by decide : (18 : Fin 20) ≠ 0), pReg_ne (by decide : (18 : Fin 20) ≠ 15),
      pReg_ne (by decide : (18 : Fin 20) ≠ 12), hs6R18],
    by simp [t, s7, pReg_ne (by decide : (19 : Fin 20) ≠ 0), pReg_ne (by decide : (19 : Fin 20) ≠ 15),
      pReg_ne (by decide : (19 : Fin 20) ≠ 12), hs6R19]⟩

/-! ### Bottom-up page construction (`buildPage12`) -/

/-- Item list whose endpoint keys are `KeyOwned12 tickets` (ready for `cloneKey12`). -/
inductive ItemOwned12 {α : Type*} (childAddr : α → ℕ) (tickets h : Rows 12) :
    List (RecordKeys.Item α) → Word → List ℕ → Prop
  | nil : ItemOwned12 childAddr tickets h [] .nil []
  | cons {e xs cell next addrs loAddr hiAddr} (row : Fin 12 → Word)
      (lookup : h.lookup cell = some row)
      (data : row 0 = .ptr (childAddr e.data))
      (lo : row 1 = .ptr loAddr) (hi : row 2 = .ptr hiAddr)
      (link : row 10 = next)
      (low : KeyOwned12 tickets h loAddr e.lo) (high : KeyOwned12 tickets h hiAddr e.hi)
      (fresh : cell ∉ addrs)
      (tail : ItemOwned12 childAddr tickets h xs next addrs) :
      ItemOwned12 childAddr tickets h (e :: xs) (.ptr cell) (cell :: addrs)

theorem ItemOwned12.mono {α} {childAddr : α → ℕ} {tickets h h' : Rows 12} {xs w addrs}
    (hl : ItemOwned12 childAddr tickets h xs w addrs)
    (hsub : ∀ i r, h.lookup i = some r → h'.lookup i = some r) :
    ItemOwned12 childAddr tickets h' xs w addrs := by
  induction hl with
  | nil => exact .nil
  | cons row lk d lo hi lnk hlo hhi hfr _ ih =>
    exact .cons row (hsub _ _ lk) d lo hi lnk (keyOwned12_mono_sub hlo hsub)
      (keyOwned12_mono_sub hhi hsub) hfr ih

theorem ItemList12.toOwned {α} {childAddr : α → ℕ} {tickets h : Rows 12} {xs w addrs}
    (hl : ItemList12 childAddr tickets h xs w addrs) :
    ItemOwned12 childAddr tickets h xs w addrs := by
  induction hl with
  | nil => exact .nil
  | cons row lk d lo hi lnk hlo hhi hfr _ ih =>
    exact .cons row lk d lo hi lnk hlo hhi hfr ih

/-- Work-list of disjoint `PageTree`s stored in `workRows` with explicit tail cell. -/
inductive WorkList12 {α : Type*} (childAddr : α → ℕ) (tickets pg workRows : Rows 12) :
    List (RecordKeys.Page α × ℕ × Finset ℕ) → Word → Option ℕ → List ℕ → Finset ℕ → Prop
  | nil : WorkList12 childAddr tickets pg workRows [] .nil none [] ∅
  | single {p nd pSet c} (row : Fin 12 → Word)
      (hlk : workRows.lookup c = some row) (h0 : row 0 = .ptr nd) (h1 : row 1 = .nil)
      (ht : PageTree childAddr tickets pg p nd pSet) (hsub : pSet ⊆ pg.keys) :
      WorkList12 childAddr tickets pg workRows [(p, nd, pSet)] (.ptr c) (some c) [c] pSet
  | cons {p nd pSet ps c next tail cRest uSet} (row : Fin 12 → Word)
      (hlk : workRows.lookup c = some row) (h0 : row 0 = .ptr nd) (h1 : row 1 = .ptr next)
      (ht : PageTree childAddr tickets pg p nd pSet) (hsub : pSet ⊆ pg.keys)
      (hfr : c ∉ cRest) (hdisP : Disjoint pSet uSet)
      (htail : WorkList12 childAddr tickets pg workRows ps (.ptr next) (some tail) cRest uSet) :
      WorkList12 childAddr tickets pg workRows ((p, nd, pSet) :: ps) (.ptr c) (some tail) (c :: cRest) (pSet ∪ uSet)

theorem WorkList12.nodup {α} {childAddr : α → ℕ} {tickets pg workRows ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet) : cs.Nodup := by
  induction hw with
  | nil => exact List.nodup_nil
  | single => exact List.nodup_singleton _
  | cons _ _ _ _ _ _ hfr _ _ ih => exact List.nodup_cons.mpr ⟨hfr, ih⟩

theorem WorkList12.length_eq {α} {childAddr : α → ℕ} {tickets pg workRows ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet) : cs.length = ps.length := by
  induction hw with
  | nil => rfl
  | single => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simpa using congrArg Nat.succ ih

theorem WorkList12.sub_pg {α} {childAddr : α → ℕ} {tickets pg workRows ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet) : uSet ⊆ pg.keys := by
  induction hw with
  | nil => exact Finset.empty_subset _
  | single _ _ _ _ _ hsub => exact hsub
  | cons _ _ _ _ _ hsub _ _ _ ih => exact Finset.union_subset hsub ih

theorem WorkList12.mono_pg {α} {childAddr : α → ℕ} {tickets pg pg' workRows ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet)
    (hkeep : ∀ k ∈ pg, pg'.lookup k = pg.lookup k) :
    WorkList12 childAddr tickets pg' workRows ps head tail cs uSet := by
  have hsubK : pg.keys ⊆ pg'.keys := fun k hk => by
    have hm := Finmap.mem_keys.mp hk
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hm)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((hkeep k hm).trans hr))
  induction hw with
  | nil => exact .nil
  | single row lk h0 h1 ht hsub =>
    exact .single row lk h0 h1 (ht.mono (fun x hx => hkeep x (Finmap.mem_keys.mp (hsub hx)))) (hsub.trans hsubK)
  | cons row lk h0 h1 ht hsub hfr hdisP _ ih =>
    exact .cons row lk h0 h1 (ht.mono (fun x hx => hkeep x (Finmap.mem_keys.mp (hsub hx)))) (hsub.trans hsubK)
      hfr hdisP ih

theorem WorkList12.mono_work {α} {childAddr : α → ℕ} {tickets pg workRows workRows' ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet)
    (heq : ∀ c ∈ cs, workRows'.lookup c = workRows.lookup c) :
    WorkList12 childAddr tickets pg workRows' ps head tail cs uSet := by
  induction hw with
  | nil => exact .nil
  | single row lk h0 h1 ht hsub =>
    exact .single row ((heq _ List.mem_cons_self).trans lk) h0 h1 ht hsub
  | cons row lk h0 h1 ht hsub hfr hdisP _ ih =>
    exact .cons row ((heq _ List.mem_cons_self).trans lk) h0 h1 ht hsub hfr hdisP
      (ih (fun x hx => heq x (List.mem_cons_of_mem _ hx)))

theorem WorkList12.tail_mem {α} {childAddr : α → ℕ} {tickets pg workRows ps head tc cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head (some tc) cs uSet) : tc ∈ cs := by
  generalize ht : some tc = ot at hw
  induction hw with
  | nil => cases ht
  | single => cases ht; exact List.mem_cons_self
  | cons _ _ _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ (ih ht)

/-- Append one fresh cell `(p, nd, pSet)` to the tail of a `WorkList12`. -/
theorem WorkList12.append_cell {α} {childAddr : α → ℕ} {tickets pg : Rows 12}
    {workRows : Rows 12} {ps head tail cs uSet}
    (hw : WorkList12 childAddr tickets pg workRows ps head tail cs uSet)
    {p nd pSet w} {wRow : Fin 12 → Word}
    (ht : PageTree childAddr tickets pg p nd pSet) (hsub : pSet ⊆ pg.keys)
    (hdis : Disjoint pSet uSet) (hwNotCs : w ∉ cs)
    (hw0 : wRow 0 = .ptr nd) (hw1 : wRow 1 = .nil) :
    match tail with
    | none =>
      WorkList12 childAddr tickets pg (workRows.insert w wRow) [(p, nd, pSet)] (.ptr w) (some w) [w] pSet
    | some tc =>
      ∃ tcRow, workRows.lookup tc = some tcRow ∧
        WorkList12 childAddr tickets pg
          ((workRows.insert tc (Function.update tcRow 1 (.ptr w))).insert w wRow)
          (ps ++ [(p, nd, pSet)]) head (some w) (cs ++ [w]) (uSet ∪ pSet) := by
  induction hw with
  | nil =>
    exact .single wRow (Finmap.lookup_insert ..) hw0 hw1 ht hsub
  | @single p0 nd0 s0 c row lk h0 h1 ht0 hsub0 =>
    refine ⟨row, lk, ?_⟩
    have hcNeW : c ≠ w := fun eq => hwNotCs (eq ▸ List.mem_cons_self)
    let wr' := (workRows.insert c (Function.update row 1 (.ptr w))).insert w wRow
    have hlkC : wr'.lookup c = some (Function.update row 1 (.ptr w)) := by
      dsimp [wr']; rw [Finmap.lookup_insert_of_ne _ hcNeW, Finmap.lookup_insert]
    have hlkW : wr'.lookup w = some wRow := Finmap.lookup_insert ..
    exact .cons (Function.update row 1 (.ptr w)) hlkC (by simp [h0]) (by simp) ht0 hsub0
      (by simp [hcNeW]) hdis.symm (.single wRow hlkW hw0 hw1 ht hsub)
  | @cons p0 nd0 s0 ps0 c next tc cRest uSet0 row lk h0 h1 ht0 hsub0 hfr hdisP htail ih =>
    have hdis0 : Disjoint pSet s0 := Disjoint.mono_right Finset.subset_union_left hdis
    have hdis1 : Disjoint pSet uSet0 := Disjoint.mono_right Finset.subset_union_right hdis
    have hcNeTc : c ≠ tc := fun eq => hfr (eq ▸ htail.tail_mem)
    have hcNeW : c ≠ w := fun eq => hwNotCs (eq ▸ List.mem_cons_self)
    obtain ⟨tcRow, hlkTc, hres⟩ := ih hdis1 (fun m => hwNotCs (List.mem_cons_of_mem _ m))
    refine ⟨tcRow, hlkTc, ?_⟩
    let wr' := (workRows.insert tc (Function.update tcRow 1 (.ptr w))).insert w wRow
    have hlkC' : wr'.lookup c = some row := by
      dsimp [wr']; rw [Finmap.lookup_insert_of_ne _ hcNeW, Finmap.lookup_insert_of_ne _ hcNeTc, lk]
    have hdisP' : Disjoint s0 (uSet0 ∪ pSet) := Finset.disjoint_union_right.mpr ⟨hdisP, hdis0.symm⟩
    have hfr' : c ∉ cRest ++ [w] := by
      intro m; rcases List.mem_append.mp m with h1 | h2
      · exact hfr h1
      · exact hcNeW (List.mem_singleton.mp h2)
    have hunion : s0 ∪ (uSet0 ∪ pSet) = s0 ∪ uSet0 ∪ pSet := (Finset.union_assoc ..).symm
    rw [← hunion]
    exact .cons row hlkC' h0 h1 ht0 hsub0 hfr' hdisP' hres

/-- Helper: append a page pointer in `pReg 0` onto `(st[1], st[2])` where `pReg 18 = .ptr st`. -/
def appendWorkCell12 : Routine PageRegs 12 :=
  .seq (pReg 17) (Barrier.allocReg (pReg 1))
    (.seq (pReg 17)
      ((ops [.write (pReg 1) 0 (pReg 0), .write (pReg 1) 1 (pReg 19),
        .read (pReg 18) 2 (pReg 2)]).code (pReg 17))
      (.seq (pReg 17)
        (.branch (.equal (pReg 2) (pReg 19))
          ((Script.atom (.write (pReg 18) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))
          ((Script.atom (.write (pReg 2) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17)))
        ((Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).code (pReg 17))))

/-- Step of Pass 1 (`buildTips12`): convert item at `st[3]` into a tip page and append to `(st[1], st[2])`. -/
def buildTipsStep12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 18) 3 (pReg 0), .read (pReg 0) 10 (pReg 1),
    .write (pReg 18) 3 (pReg 1)]).code (pReg 17))
    (.seq (pReg 17) makeTip12
      (.seq (pReg 17) appendWorkCell12
        (.seq (pReg 17) ((Script.atom (.read (pReg 18) 3 (pReg 1)) : Script PageRegs 12).code (pReg 17))
          (.branch (.equal (pReg 1) (pReg 19))
            ((assign (.constant 1 (pReg 14))).code (pReg 17))
            ((assign (.clear (pReg 14))).code (pReg 17))))))

/-- Pass 1: build tip pages for every item in non-empty `ItemOwned12` (`pReg 0`), storing work-list in `st[0]`. -/
def buildTips12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.write (pReg 18) 3 (pReg 0), .write (pReg 18) 1 (pReg 19),
    .write (pReg 18) 2 (pReg 19), .assignment (.clear (pReg 14))]).code (pReg 17))
    (.seq (pReg 17) (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) buildTipsStep12)
      ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)]).code (pReg 17)))

/-- Pop first work cell from `st[0]`, release it, put its page in `pReg 0` and next cell in `pReg 3`. -/
def pairPopFirst12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 18) 0 (pReg 2), .read (pReg 2) 0 (pReg 0),
    .read (pReg 2) 1 (pReg 3)]).code (pReg 17))
    (Barrier.freeReg (pReg 2))

/-- Pair case (2+ remaining cells): pop second cell from `pReg 3`, release it, call `makeFork12`, append. -/
def pairTwoBranch12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 3) 0 (pReg 1), .read (pReg 3) 1 (pReg 4),
    .write (pReg 18) 0 (pReg 4)]).code (pReg 17))
    (.seq (pReg 17) (Barrier.freeReg (pReg 3))
      (.seq (pReg 17) makeFork12 appendWorkCell12))

/-- Odd leftover case (1 remaining cell): set `st[0] := .nil`, append `pReg 0`. -/
def pairOneBranch12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((Script.atom (.write (pReg 18) 0 (pReg 19)) : Script PageRegs 12).code (pReg 17))
    appendWorkCell12

/-- One step of `pairPass12`. -/
def pairPassStep12 : Routine PageRegs 12 :=
  .seq (pReg 17) pairPopFirst12
    (.seq (pReg 17) (.branch (.equal (pReg 3) (pReg 19)) pairOneBranch12 pairTwoBranch12)
      (.seq (pReg 17) ((Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).code (pReg 17))
        (.branch (.equal (pReg 1) (pReg 19))
          ((assign (.constant 1 (pReg 14))).code (pReg 17))
          ((assign (.clear (pReg 14))).code (pReg 17)))))

/-- One full pairwise pass `RecordKeys.Page.pairs` over `st[0]`, writing new list back to `st[0]`. -/
def pairPass12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.write (pReg 18) 1 (pReg 19), .write (pReg 18) 2 (pReg 19),
    .assignment (.clear (pReg 14))]).code (pReg 17))
    (.seq (pReg 17) (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) pairPassStep12)
      ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)]).code (pReg 17)))

/-- Refresh collapse loop flag (`pReg 14 := .nil` iff `st[0]` has ≥ 2 cells). -/
def collapseCheck12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)]).code (pReg 17))
    (.branch (.equal (pReg 2) (pReg 19))
      ((assign (.constant 1 (pReg 14))).code (pReg 17))
      ((assign (.clear (pReg 14))).code (pReg 17)))

/-- Full bottom-up page builder matching `RecordKeys.Page.build`:
takes non-empty `ItemOwned12` head in `pReg 0`, `.nil` in `pReg 19`;
allocates fresh page in `pReg 0` (root) and `pReg 15` (arena head), releasing all temp cells! -/
def buildPage12 : Routine PageRegs 12 :=
  .seq (pReg 17) ((assign (.clear (pReg 15))).code (pReg 17))
    (.seq (pReg 17) (Barrier.allocReg (pReg 18))
      (.seq (pReg 17) buildTips12
        (.seq (pReg 17) collapseCheck12
          (.seq (pReg 17)
            (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17)
              (.seq (pReg 17) pairPass12 collapseCheck12))
            (.seq (pReg 17) ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 0 (pReg 0)]).code (pReg 17))
              (.seq (pReg 17) (Barrier.freeReg (pReg 1)) (Barrier.freeReg (pReg 18))))))))

private def optTailWord : Option ℕ → Word
  | none => .nil
  | some c => .ptr c

private theorem appendWorkCell12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows restFrame : Rows 12}
    {stAddr : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {p : RecordKeys.Page α} {nd : ℕ} {pSet : Finset ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)))
    (hstNotW : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotF : stAddr ∉ restFrame)
    (hdisWP : outWorkRows.Disjoint pg) (hdisWF : outWorkRows.Disjoint restFrame)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail)
    (hp : PageTree childAddr tickets pg p nd pSet) (hpSub : pSet ⊆ pg.keys)
    (hdisP : Disjoint pSet outSet)
    (r0 : s.reg (pReg 0) = .ptr nd)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (outWorkRows' : Rows 12) (w : ℕ) (stRow' : Fin 12 → Word) (outHead' : Word),
      appendWorkCell12.Runs s t 20 (s.size + 1) ∧
      t.size = s.size + 1 ∧
      w ∉ outWorkRows ∧ w ∉ pg ∧ w ∉ restFrame ∧ w ≠ stAddr ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg ∪ restFrame)) ∧
      outWorkRows'.Disjoint pg ∧ outWorkRows'.Disjoint restFrame ∧ stAddr ∉ outWorkRows' ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      WorkList12 childAddr tickets pg outWorkRows' (outPs ++ [(p, nd, pSet)]) outHead' (some w) (outCells ++ [w]) (outSet ∪ pSet) ∧
      stRow' 0 = stRow 0 ∧ stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧ stRow' 3 = stRow 3 ∧
      t.reg (pReg 15) = s.reg (pReg 15) ∧ t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  let stRows : Rows 12 := (∅ : Rows 12).insert stAddr stRow
  have hstDisRest : stRows.Disjoint (outWorkRows ∪ (pg ∪ restFrame)) := fun k ha hb => by
    rcases Finmap.mem_insert.mp ha with rfl | h
    · rw [Finmap.mem_union] at hb
      rcases hb with hw | hpf
      · exact hstNotW hw
      · exact (Finmap.mem_union.mp hpf).elim hstNotP hstNotF
    · exact (Finmap.notMem_empty h).elim
  -- 1. allocReg (pReg 1) -> fresh w
  let w := s.heap.keys.sup Nat.succ
  have hwFresh : w ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hwNotS : w ∉ s.heap := fun m => hwFresh (Finmap.mem_keys.mpr m)
  have hwNotSt : w ≠ stAddr := fun eq => hwNotS (by rw [hheap, Finmap.mem_union]; exact .inl (eq ▸ rows_mem_insert_self ..))
  have hwNotW : w ∉ outWorkRows := fun m => hwNotS (by rw [hheap, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inl m))
  have hwNotP : w ∉ pg := fun m => hwNotS (by rw [hheap, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inl m)))
  have hwNotF : w ∉ restFrame := fun m => hwNotS (by rw [hheap, Finmap.mem_union, Finmap.mem_union, Finmap.mem_union]; exact .inr (.inr (.inr m)))
  have hwNotCs : w ∉ outCells := fun m => hwNotW (Finmap.mem_keys.mp (houtKeys ▸ List.mem_toFinset.mpr m))
  have halloc := DCH.Unified.Barrier.allocReg_runs s (pReg 1)
  let s1 : Store PageRegs 12 := ⟨Function.update s.reg (pReg 1) (.ptr w), s.heap.insert w (fun _ => .nil)⟩
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert w (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem hwFresh]
  -- 2. write w[0]:=nd, w[1]:=.nil, read st[2]->pReg 2
  let wRow : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr nd)) 1 .nil
  let s2 : Store PageRegs 12 := ⟨Function.update s1.reg (pReg 2) (optTailWord outTail), s.heap.insert w wRow⟩
  have hs1R1 : s1.reg (pReg 1) = .ptr w := by simp [s1]
  have hs1R0 : s1.reg (pReg 0) = .ptr nd := by simp [s1, pReg_ne (by decide : (0 : Fin 20) ≠ 1), r0]
  have hs1R18 : s1.reg (pReg 18) = .ptr stAddr := by simp [s1, pReg_ne (by decide : (18 : Fin 20) ≠ 1), r18]
  have hs1R19 : s1.reg (pReg 19) = .nil := by simp [s1, pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19]
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  have hh1 : s1.heap = s.heap.insert w (fun _ => .nil) := rfl
  have hwInit : (ops [.write (pReg 1) 0 (pReg 0), .write (pReg 1) 1 (pReg 19),
      .read (pReg 18) 2 (pReg 2)] : Script PageRegs 12).exec s1 = some s2 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs1R1, hs1R0, hs1R18, hs1R19, hh1,
      Finmap.insert_insert, Finmap.lookup_insert_of_ne _ hwNotSt.symm, hlkSt, hst2, s2, wRow]
  have hrun2 : ((ops [.write (pReg 1) 0 (pReg 0), .write (pReg 1) 1 (pReg 19),
      .read (pReg 18) 2 (pReg 2)] : Script PageRegs 12).code (pReg 17)).Runs s1 s2 6 (s.size + 1) :=
    ((ops [.write (pReg 1) 0 (pReg 0), .write (pReg 1) 1 (pReg 19),
      .read (pReg 18) 2 (pReg 2)] : Script PageRegs 12).sound (pReg 17) hwInit).1.mono
      (by simp [Script.cost, ops]) (by rw [hs1Sz])
  have hs2Sz : s2.size = s.size + 1 := by
    change (s.heap.insert w wRow).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem hwFresh]
  have hs2R1 : s2.reg (pReg 1) = .ptr w := by simp [s2, pReg_ne (by decide : (1 : Fin 20) ≠ 2), hs1R1]
  have hs2R2 : s2.reg (pReg 2) = optTailWord outTail := by simp [s2]
  have hs2R15 : s2.reg (pReg 15) = s.reg (pReg 15) := by
    simp [s2, s1, pReg_ne (by decide : (15 : Fin 20) ≠ 2), pReg_ne (by decide : (15 : Fin 20) ≠ 1)]
  have hs2R18 : s2.reg (pReg 18) = .ptr stAddr := by simp [s2, pReg_ne (by decide : (18 : Fin 20) ≠ 2), hs1R18]
  have hs2R19 : s2.reg (pReg 19) = .nil := by simp [s2, pReg_ne (by decide : (19 : Fin 20) ≠ 2), hs1R19]
  have hlkSt2 : s2.heap.lookup stAddr = some stRow := by
    change (s.heap.insert w wRow).lookup stAddr = some stRow
    rw [Finmap.lookup_insert_of_ne _ hwNotSt.symm, hlkSt]
  have happ := hout.append_cell (wRow := wRow) hp hpSub hdisP hwNotCs
    (by simp [wRow]) (by simp [wRow])
  cases outTail with
  | none =>
    have hnilPs : outPs = [] := by cases hout; rfl
    have hnilCs : outCells = [] := by cases hout; rfl
    have hnilSet : outSet = ∅ := by cases hout; rfl
    subst hnilPs; subst hnilCs; subst hnilSet
    have htest : (Comparison.equal (pReg 2) (pReg 19)).target s2 = some true := by
      simp [Comparison.target, hs2R2, optTailWord, hs2R19]
    let stRow1 := Function.update stRow 1 (.ptr w)
    let stRow' := Function.update stRow1 2 (.ptr w)
    let s3 : Store PageRegs 12 := ⟨s2.reg, s2.heap.insert stAddr stRow1⟩
    let t : Store PageRegs 12 := ⟨s2.reg, s2.heap.insert stAddr stRow'⟩
    have hev3 : (Script.atom (.write (pReg 18) 1 (pReg 1)) : Script PageRegs 12).exec s2 = some s3 := by
      simp [Script.exec, Atom.exec, hs2R18, hs2R1, hlkSt2, s3, stRow1]
    have hrun3 : (Routine.branch (.equal (pReg 2) (pReg 19))
        ((Script.atom (.write (pReg 18) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))
        ((Script.atom (.write (pReg 2) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))).Runs s2 s3 3 (s.size + 1) :=
      (Routine.branch_runs
        (Q := (Script.atom (.write (pReg 2) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))
        htest ((Script.atom (.write (pReg 18) 1 (pReg 1))).sound (pReg 17) hev3).1).mono
        (by simp [Script.cost]) (by rw [hs2Sz]; simp)
    have hstIn2 : stAddr ∈ s2.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt2)
    have hs3Sz : s3.size = s.size + 1 := by
      change (s2.heap.insert stAddr stRow1).keys.card = s.size + 1
      rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstIn2]; exact hs2Sz
    have hev4 : (Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).exec s3 = some t := by
      simp [Script.exec, Atom.exec, s3, t, stRow', hs2R18, hs2R1, Finmap.insert_insert]
    have hrun4 : ((Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).code (pReg 17)).Runs s3 t 2 (s.size + 1) :=
      ((Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).sound (pReg 17) hev4).1.mono
        (by simp [Script.cost]) (by rw [hs3Sz])
    have hrunAll : appendWorkCell12.Runs s t 20 (s.size + 1) :=
      (Routine.seq_runs (pReg 17) halloc
        (Routine.seq_runs (pReg 17) hrun2 (Routine.seq_runs (pReg 17) hrun3 hrun4))).mono
        (by omega) (by omega)
    let outWorkRows' := outWorkRows.insert w wRow
    have hdisWP' : outWorkRows'.Disjoint pg := fun k ha hb =>
      (Finmap.mem_insert.mp ha).elim (fun eq => hwNotP (eq ▸ hb)) (fun m => hdisWP k m hb)
    have hdisWF' : outWorkRows'.Disjoint restFrame := fun k ha hb =>
      (Finmap.mem_insert.mp ha).elim (fun eq => hwNotF (eq ▸ hb)) (fun m => hdisWF k m hb)
    have hstNotW' : stAddr ∉ outWorkRows' := fun m =>
      (Finmap.mem_insert.mp m).elim hwNotSt.symm hstNotW
    have hheapT : t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg ∪ restFrame)) := by
      change (s.heap.insert w wRow).insert stAddr stRow' = _
      apply Finmap.ext_lookup; intro k
      by_cases hks : k = stAddr
      · subst k
        rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hks]
        have hnotSt : k ∉ (∅ : Rows 12).insert stAddr stRow' := fun m => (Finmap.mem_insert.mp m).elim hks Finmap.notMem_empty
        rw [Finmap.lookup_union_right hnotSt]
        by_cases hkw : k = w
        · subst k
          rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hkw, hheap]
          have hnotSt0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hks Finmap.notMem_empty
          rw [Finmap.lookup_union_right hnotSt0]
          by_cases hkm : k ∈ outWorkRows
          · rw [Finmap.lookup_union_left hkm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hkm)),
              Finmap.lookup_insert_of_ne _ hkw]
          · have hkm' : k ∉ outWorkRows' := fun m => (Finmap.mem_insert.mp m).elim hkw hkm
            rw [Finmap.lookup_union_right hkm, Finmap.lookup_union_right hkm']
    have htSz : t.size = s.size + 1 := by
      change (s2.heap.insert stAddr stRow').keys.card = s.size + 1
      rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstIn2]; exact hs2Sz
    exact ⟨t, outWorkRows', w, stRow', .ptr w, hrunAll, htSz, hwNotW, hwNotP, hwNotF, hwNotSt,
      hheapT, hdisWP', hdisWF', hstNotW',
      by rw [rows_keys_insert_eq, houtKeys]; simp, by simpa using happ,
      by simp [stRow', stRow1], by simp [stRow', stRow1], by simp [stRow'], by simp [stRow', stRow1],
      hs2R15, hs2R18, hs2R19⟩
  | some tc =>
    obtain ⟨tcRow, hlkTcW, hwl'⟩ := happ
    have htcInW : tc ∈ outWorkRows := Finmap.mem_of_lookup_eq_some hlkTcW
    have htcNeSt : tc ≠ stAddr := fun eq => hstNotW (eq ▸ htcInW)
    have htcNeW : tc ≠ w := fun eq => hwNotW (eq ▸ htcInW)
    have hlkTc2 : s2.heap.lookup tc = some tcRow := by
      change (s.heap.insert w wRow).lookup tc = some tcRow
      rw [Finmap.lookup_insert_of_ne _ htcNeW, hheap]
      have hnotSt0 : tc ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim htcNeSt Finmap.notMem_empty
      rw [Finmap.lookup_union_right hnotSt0, Finmap.lookup_union_left htcInW, hlkTcW]
    have htest : (Comparison.equal (pReg 2) (pReg 19)).target s2 = some false := by
      simp [Comparison.target, hs2R2, optTailWord, hs2R19]
    let tcRow' := Function.update tcRow 1 (.ptr w)
    let stRow' := Function.update stRow 2 (.ptr w)
    let s3 : Store PageRegs 12 := ⟨s2.reg, s2.heap.insert tc tcRow'⟩
    let t : Store PageRegs 12 := ⟨s2.reg, s3.heap.insert stAddr stRow'⟩
    have hev3 : (Script.atom (.write (pReg 2) 1 (pReg 1)) : Script PageRegs 12).exec s2 = some s3 := by
      simp [Script.exec, Atom.exec, hs2R2, optTailWord, hs2R1, hlkTc2, s3, tcRow']
    have hrun3 : (Routine.branch (.equal (pReg 2) (pReg 19))
        ((Script.atom (.write (pReg 18) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))
        ((Script.atom (.write (pReg 2) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))).Runs s2 s3 3 (s.size + 1) :=
      (Routine.branch_runs
        (P := (Script.atom (.write (pReg 18) 1 (pReg 1)) : Script PageRegs 12).code (pReg 17))
        htest ((Script.atom (.write (pReg 2) 1 (pReg 1))).sound (pReg 17) hev3).1).mono
        (by simp [Script.cost]) (by rw [hs2Sz]; simp)
    have htcIn2 : tc ∈ s2.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkTc2)
    have hs3Sz : s3.size = s.size + 1 := by
      change (s2.heap.insert tc tcRow').keys.card = s.size + 1
      rw [rows_keys_insert_eq, Finset.insert_eq_of_mem htcIn2]; exact hs2Sz
    have hlkSt3 : s3.heap.lookup stAddr = some stRow := by
      change (s2.heap.insert tc tcRow').lookup stAddr = some stRow
      rw [Finmap.lookup_insert_of_ne _ htcNeSt.symm, hlkSt2]
    have hev4 : (Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).exec s3 = some t := by
      simp [Script.exec, Atom.exec, s3, t, stRow', hs2R18, hs2R1, hlkSt3]
    have hrun4 : ((Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).code (pReg 17)).Runs s3 t 2 (s.size + 1) :=
      ((Script.atom (.write (pReg 18) 2 (pReg 1)) : Script PageRegs 12).sound (pReg 17) hev4).1.mono
        (by simp [Script.cost]) (by rw [hs3Sz])
    have hrunAll : appendWorkCell12.Runs s t 20 (s.size + 1) :=
      (Routine.seq_runs (pReg 17) halloc
        (Routine.seq_runs (pReg 17) hrun2 (Routine.seq_runs (pReg 17) hrun3 hrun4))).mono
        (by omega) (by omega)
    let outWorkRows' := (outWorkRows.insert tc tcRow').insert w wRow
    have hdisWP' : outWorkRows'.Disjoint pg := fun k ha hb => by
      rcases Finmap.mem_insert.mp ha with rfl | h1
      · exact hwNotP hb
      · rcases Finmap.mem_insert.mp h1 with rfl | h2
        · exact hdisWP _ htcInW hb
        · exact hdisWP k h2 hb
    have hdisWF' : outWorkRows'.Disjoint restFrame := fun k ha hb => by
      rcases Finmap.mem_insert.mp ha with rfl | h1
      · exact hwNotF hb
      · rcases Finmap.mem_insert.mp h1 with rfl | h2
        · exact hdisWF _ htcInW hb
        · exact hdisWF k h2 hb
    have hstNotW' : stAddr ∉ outWorkRows' := fun m => by
      rcases Finmap.mem_insert.mp m with h1 | h2
      · exact hwNotSt h1.symm
      · rcases Finmap.mem_insert.mp h2 with h3 | h4
        · exact htcNeSt h3.symm
        · exact hstNotW h4
    have hheapT : t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg ∪ restFrame)) := by
      change ((s.heap.insert w wRow).insert tc tcRow').insert stAddr stRow' = _
      apply Finmap.ext_lookup; intro k
      by_cases hks : k = stAddr
      · subst k
        rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hks]
        have hnotSt : k ∉ (∅ : Rows 12).insert stAddr stRow' := fun m => (Finmap.mem_insert.mp m).elim hks Finmap.notMem_empty
        rw [Finmap.lookup_union_right hnotSt]
        by_cases hkw : k = w
        · subst k
          rw [Finmap.lookup_insert_of_ne _ htcNeW.symm, Finmap.lookup_insert,
            Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
        · by_cases hkt : k = tc
          · subst k
            rw [Finmap.lookup_insert,
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (rows_mem_insert_self ..))),
              Finmap.lookup_insert_of_ne _ htcNeW, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hkt, Finmap.lookup_insert_of_ne _ hkw, hheap]
            have hnotSt0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hks Finmap.notMem_empty
            rw [Finmap.lookup_union_right hnotSt0]
            by_cases hkm : k ∈ outWorkRows
            · rw [Finmap.lookup_union_left hkm,
                Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr hkm)))),
                Finmap.lookup_insert_of_ne _ hkw, Finmap.lookup_insert_of_ne _ hkt]
            · have hkm' : k ∉ outWorkRows' := fun m =>
                (Finmap.mem_insert.mp m).elim hkw (fun m' => (Finmap.mem_insert.mp m').elim hkt hkm)
              rw [Finmap.lookup_union_right hkm, Finmap.lookup_union_right hkm']
    have hstIn3 : stAddr ∈ s3.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt3)
    have htSz : t.size = s.size + 1 := by
      change (s3.heap.insert stAddr stRow').keys.card = s.size + 1
      rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstIn3]; exact hs3Sz
    have hkeys' : outWorkRows'.keys = (outCells ++ [w]).toFinset := by
      rw [rows_keys_insert_eq, rows_keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr htcInW),
        houtKeys]
      ext x; simp [or_comm]
    exact ⟨t, outWorkRows', w, stRow', outHead, hrunAll, htSz, hwNotW, hwNotP, hwNotF, hwNotSt,
      hheapT, hdisWP', hdisWF', hstNotW', hkeys', hwl',
      by simp [stRow'], by simp [stRow', hst1], by simp [stRow'], by simp [stRow'],
      hs2R15, hs2R18, hs2R19⟩

private theorem rows_keys_union_card {a b : Rows 12} (hdis : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  have hkeys : (a ∪ b).keys = a.keys ∪ b.keys := by
    ext k; simp [Finmap.mem_keys, Finmap.mem_union]
  have hd : Disjoint a.keys b.keys := by
    rw [Finset.disjoint_left]; intro k ha hb
    exact hdis k (Finmap.mem_keys.mp ha) (Finmap.mem_keys.mp hb)
  rw [hkeys, Finset.card_union_of_disjoint hd]

private theorem heap4_to_pg {stRows workRows pg restFrame : Rows 12}
    (hdisSP : stRows.Disjoint pg) (hdisWP : workRows.Disjoint pg) (hdisPF : pg.Disjoint restFrame) :
    stRows ∪ (workRows ∪ (pg ∪ restFrame)) = pg ∪ (stRows ∪ (workRows ∪ restFrame)) ∧
      pg.Disjoint (stRows ∪ (workRows ∪ restFrame)) := by
  have hdis : pg.Disjoint (stRows ∪ (workRows ∪ restFrame)) := fun k hp hr => by
    rw [Finmap.mem_union] at hr
    rcases hr with hs | hwr
    · exact hdisSP k hs hp
    · rw [Finmap.mem_union] at hwr
      rcases hwr with hw | hf
      · exact hdisWP k hw hp
      · exact hdisPF k hp hf
  refine ⟨?_, hdis⟩
  apply Finmap.ext_lookup; intro k
  by_cases hs : k ∈ stRows
  · have hp : k ∉ pg := fun m => hdisSP k hs m
    rw [Finmap.lookup_union_left hs, Finmap.lookup_union_right hp, Finmap.lookup_union_left hs]
  · rw [Finmap.lookup_union_right hs]
    by_cases hw : k ∈ workRows
    · have hp : k ∉ pg := fun m => hdisWP k hw m
      rw [Finmap.lookup_union_left hw, Finmap.lookup_union_right hp,
        Finmap.lookup_union_right hs, Finmap.lookup_union_left hw]
    · rw [Finmap.lookup_union_right hw]
      by_cases hp : k ∈ pg
      · rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
      · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
          Finmap.lookup_union_right hs, Finmap.lookup_union_right hw]

private theorem heap4_from_pg {stAddr : ℕ} {stRow : Fin 12 → Word} {workRows pg' restFrame : Rows 12}
    (hdis : pg'.Disjoint (((∅ : Rows 12).insert stAddr stRow) ∪ (workRows ∪ restFrame))) :
    stAddr ∉ pg' ∧ workRows.Disjoint pg' ∧ pg'.Disjoint restFrame ∧
      pg' ∪ (((∅ : Rows 12).insert stAddr stRow) ∪ (workRows ∪ restFrame)) =
        ((∅ : Rows 12).insert stAddr stRow) ∪ (workRows ∪ (pg' ∪ restFrame)) := by
  have hstNotP : stAddr ∉ pg' := fun hp =>
    hdis stAddr hp (Finmap.mem_union.mpr (.inl (rows_mem_insert_self ..)))
  have hdisWP : workRows.Disjoint pg' := fun k hw hp =>
    hdis k hp (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hw))))
  have hdisPF : pg'.Disjoint restFrame := fun k hp hf =>
    hdis k hp (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hf))))
  have hstDisP : ((∅ : Rows 12).insert stAddr stRow).Disjoint pg' := fun k hs hp =>
    (Finmap.mem_insert.mp hs).elim (fun eq => hstNotP (eq ▸ hp)) Finmap.notMem_empty
  refine ⟨hstNotP, hdisWP, hdisPF, ?_⟩
  apply Finmap.ext_lookup; intro k
  by_cases hs : k ∈ ((∅ : Rows 12).insert stAddr stRow)
  · have hp : k ∉ pg' := fun m => hstDisP k hs m
    rw [Finmap.lookup_union_right hp, Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
  · rw [Finmap.lookup_union_right hs]
    by_cases hw : k ∈ workRows
    · have hp : k ∉ pg' := fun m => hdisWP k hw m
      rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hs,
        Finmap.lookup_union_left hw, Finmap.lookup_union_left hw]
    · rw [Finmap.lookup_union_right hw]
      by_cases hp : k ∈ pg'
      · rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
      · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hs,
          Finmap.lookup_union_right hw, Finmap.lookup_union_right hp]

private def itemFlag {α : Type*} : List (RecordKeys.Item α) → Word
  | [] => .scalar 1
  | _ :: _ => .nil

private theorem buildTipsStep12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows restFrame : Rows 12}
    {stAddr : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {arenaList : List ℕ}
    {e : RecordKeys.Item α} {rem : List (RecordKeys.Item α)} {curIt : ℕ} {remAddrs : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)))
    (hstNotW : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotF : stAddr ∉ restFrame)
    (hdisWP : outWorkRows.Disjoint pg) (hdisWF : outWorkRows.Disjoint restFrame) (hdisPF : pg.Disjoint restFrame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hcov : outSet = arenaList.toFinset)
    (hit : ItemOwned12 childAddr tickets restFrame (e :: rem) (.ptr curIt) (curIt :: remAddrs))
    (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail) (hst3 : stRow 3 = .ptr curIt)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' outWorkRows' : Rows 12) (arenaList' : List ℕ)
      (stRow' : Fin 12 → Word) (outHead' nextW : Word) (w nd : ℕ) (pSet : Finset ℕ),
      buildTipsStep12.Runs s t 130 (s.size + 4) ∧
      t.size = s.size + 4 ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ restFrame)) ∧
      stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧
      outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint restFrame ∧ pg'.Disjoint restFrame ∧
      pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      WorkList12 childAddr tickets pg' outWorkRows' (outPs ++ [(.tip e, nd, pSet)])
        outHead' (some w) (outCells ++ [w]) (outSet ∪ pSet) ∧
      outSet ∪ pSet = arenaList'.toFinset ∧
      ItemOwned12 childAddr tickets restFrame rem nextW remAddrs ∧
      stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧ stRow' 3 = nextW ∧
      t.reg (pReg 14) = itemFlag rem ∧
      t.reg (pReg 15) = Arena.front arenaList' .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  cases hit with
  | @cons _ _ _ nextW _ loSrc hiSrc itRow hlkItF hit0 hit1 hit2 hit10 hloF hhiF _ hrem =>
    have hcurInF : curIt ∈ restFrame := Finmap.mem_of_lookup_eq_some hlkItF
    have hcurNeSt : curIt ≠ stAddr := fun eq => hstNotF (eq ▸ hcurInF)
    have hcurNotW : curIt ∉ outWorkRows := fun m => hdisWF curIt m hcurInF
    have hcurNotP : curIt ∉ pg := fun m => hdisPF curIt m hcurInF
    have hlkSt : s.heap.lookup stAddr = some stRow := by
      rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    have hlkCurS : s.heap.lookup curIt = some itRow := by
      rw [hheap]
      have hnotSt : curIt ∉ ((∅ : Rows 12).insert stAddr stRow) := fun m =>
        (Finmap.mem_insert.mp m).elim hcurNeSt Finmap.notMem_empty
      rw [Finmap.lookup_union_right hnotSt, Finmap.lookup_union_right hcurNotW,
        Finmap.lookup_union_right hcurNotP, hlkItF]
    -- 1. read st[3]->pReg 0, curIt[10]->pReg 1, write st[3]:=pReg 1
    let stRow1 := Function.update stRow 3 nextW
    let s1 : Store PageRegs 12 :=
      ⟨Function.update (Function.update s.reg (pReg 0) (.ptr curIt)) (pReg 1) nextW,
        s.heap.insert stAddr stRow1⟩
    have hev1 : (ops [.read (pReg 18) 3 (pReg 0), .read (pReg 0) 10 (pReg 1),
        .write (pReg 18) 3 (pReg 1)] : Script PageRegs 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Store.put, r18, hlkSt, hst3, hlkCurS, hit10, s1, stRow1,
        pReg_ne (by decide : (18 : Fin 20) ≠ 0), pReg_ne (by decide : (18 : Fin 20) ≠ 1)]
    have hrun1 : ((ops [.read (pReg 18) 3 (pReg 0), .read (pReg 0) 10 (pReg 1),
        .write (pReg 18) 3 (pReg 1)] : Script PageRegs 12).code (pReg 17)).Runs s s1 6 s.size :=
      ((ops [.read (pReg 18) 3 (pReg 0), .read (pReg 0) 10 (pReg 1),
        .write (pReg 18) 3 (pReg 1)] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
        (by simp [Script.cost, ops]) le_rfl
    have hstInS : stAddr ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt)
    have hs1Sz : s1.size = s.size := by
      change (s.heap.insert stAddr stRow1).keys.card = s.heap.keys.card
      rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstInS]
    have hs1Heap4 : s1.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg ∪ restFrame)) := by
      change s.heap.insert stAddr stRow1 = _
      rw [hheap]
      apply Finmap.ext_lookup; intro k
      by_cases hk : k = stAddr
      · subst k
        rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
      · have hnot1 : k ∉ (∅ : Rows 12).insert stAddr stRow1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
        have hnot0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
        rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot1, Finmap.lookup_union_right hnot0]
    let stRows1 : Rows 12 := (∅ : Rows 12).insert stAddr stRow1
    have hdisSP1 : stRows1.Disjoint pg := fun k ha hb =>
      (Finmap.mem_insert.mp ha).elim (fun eq => hstNotP (eq ▸ hb)) Finmap.notMem_empty
    have hdisSF1 : stRows1.Disjoint restFrame := fun k ha hb =>
      (Finmap.mem_insert.mp ha).elim (fun eq => hstNotF (eq ▸ hb)) Finmap.notMem_empty
    obtain ⟨hs1HeapPg, hdisPgFrame⟩ := heap4_to_pg hdisSP1 hdisWP hdisPF
    have hs1Heap : s1.heap = pg ∪ (stRows1 ∪ (outWorkRows ∪ restFrame)) := hs1Heap4.trans hs1HeapPg
    have hrfSub1 : ∀ i r, restFrame.lookup i = some r → s1.heap.lookup i = some r := by
      intro i r hi
      have hm : i ∈ restFrame := Finmap.mem_of_lookup_eq_some hi
      have h1 : i ∉ stRows1 := fun m => hdisSF1 i m hm
      have h2 : i ∉ outWorkRows := fun m => hdisWF i m hm
      have h3 : i ∉ pg := fun m => hdisPF i m hm
      rw [hs1Heap4, Finmap.lookup_union_right h1, Finmap.lookup_union_right h2,
        Finmap.lookup_union_right h3, hi]
    -- 2. makeTip12
    obtain ⟨s2, pg', nd, loA, hiA, hrunTip, hs2HeapPg, hdisPg'Frame, hpg'Keys, hndAr', hspAr',
        hptTip, hdisNewAr, hpgKeep, hs2R0, hs2R15, hs2R19, _, _, hs2R18⟩ :=
      makeTip12_runs s1 hs1Heap hdisPgFrame hpgKeys hndAr hspAr rfl
        (hrfSub1 _ _ hlkItF) hit0 hit1 hit2
        (keyOwned12_mono_sub hloF hrfSub1) (keyOwned12_mono_sub hhiF hrfSub1)
        (by simp [s1, pReg_ne (by decide : (0 : Fin 20) ≠ 1)])
        (by simp [s1, pReg_ne (by decide : (15 : Fin 20) ≠ 1), pReg_ne (by decide : (15 : Fin 20) ≠ 0), r15])
        (by simp [s1, pReg_ne (by decide : (19 : Fin 20) ≠ 1), pReg_ne (by decide : (19 : Fin 20) ≠ 0), r19])
    have hs2R18' : s2.reg (pReg 18) = .ptr stAddr := by
      rw [hs2R18]; simp [s1, pReg_ne (by decide : (18 : Fin 20) ≠ 1), pReg_ne (by decide : (18 : Fin 20) ≠ 0), r18]
    obtain ⟨hstNotP', hdisWP', hdisPF', hreassoc2⟩ := heap4_from_pg hdisPg'Frame
    have hs2Heap4 : s2.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg' ∪ restFrame)) :=
      hs2HeapPg.trans hreassoc2
    have hs2Sz : s2.size = s.size + 3 := by
      have h1 : s1.size = pg.keys.card + (stRows1 ∪ (outWorkRows ∪ restFrame)).keys.card := by
        change s1.heap.keys.card = _; rw [hs1Heap, rows_keys_union_card hdisPgFrame]
      have h2 : s2.size = pg'.keys.card + (stRows1 ∪ (outWorkRows ∪ restFrame)).keys.card := by
        change s2.heap.keys.card = _; rw [hs2HeapPg, rows_keys_union_card hdisPg'Frame]
      have hc1 : pg.keys.card = arenaList.length := by rw [hpgKeys, List.toFinset_card_of_nodup hndAr]
      have hc2 : pg'.keys.card = arenaList.length + 3 := by
        rw [hpg'Keys, List.toFinset_card_of_nodup hndAr']; simp
      omega
    have hrunTip' : makeTip12.Runs s1 s2 90 (s.size + 3) := hrunTip.mono le_rfl (by omega)
    -- 3. appendWorkCell12
    have hout' : WorkList12 childAddr tickets pg' outWorkRows outPs outHead outTail outCells outSet :=
      hout.mono_pg hpgKeep
    have htipSub : ({nd, loA, hiA} : Finset ℕ) ⊆ pg'.keys := by
      rw [hpg'Keys]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]; rcases hx with rfl | rfl | rfl <;> simp
    have hdisTipOut : Disjoint ({nd, loA, hiA} : Finset ℕ) outSet :=
      Disjoint.mono_right (hpgKeys ▸ hout.sub_pg) hdisNewAr
    obtain ⟨s3, outWorkRows', w, stRow', outHead', hrunApp, hs3Sz0, _, _, _, _,
        hs3Heap4, hdisWP'', hdisWF', hstNotW', houtKeys', hwl',
        _, hst'1, hst'2, hst'3, hs3R15, hs3R18, hs3R19⟩ :=
      appendWorkCell12_runs s2 hs2Heap4 hstNotW hstNotP' hstNotF hdisWP' hdisWF
        houtKeys hout' (by simp [stRow1, hst1]) (by simp [stRow1, hst2])
        hptTip htipSub hdisTipOut hs2R0 hs2R18' hs2R19
    have hs3Sz : s3.size = s.size + 4 := by omega
    have hrunApp' : appendWorkCell12.Runs s2 s3 20 (s.size + 4) := hrunApp.mono le_rfl (by omega)
    have hst'3' : stRow' 3 = nextW := by rw [hst'3]; simp [stRow1]
    have hlkSt3 : s3.heap.lookup stAddr = some stRow' := by
      rw [hs3Heap4, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    -- 4. read st[3]->pReg 1, branch pReg 1 == pReg 19 -> pReg 14 := itemFlag rem
    let s4 : Store PageRegs 12 := s3.put (pReg 1) nextW
    have hev4 : (Script.atom (.read (pReg 18) 3 (pReg 1)) : Script PageRegs 12).exec s3 = some s4 := by
      simp [Script.exec, Atom.exec, hs3R18, hlkSt3, hst'3', s4]
    have hrun4 : ((Script.atom (.read (pReg 18) 3 (pReg 1)) : Script PageRegs 12).code (pReg 17)).Runs s3 s4 2 (s.size + 4) :=
      ((Script.atom (.read (pReg 18) 3 (pReg 1)) : Script PageRegs 12).sound (pReg 17) hev4).1.mono
        (by simp [Script.cost]) (by rw [hs3Sz])
    let t : Store PageRegs 12 := s4.put (pReg 14) (itemFlag rem)
    have hs4R1 : s4.reg (pReg 1) = nextW := by simp [s4, Store.put]
    have hs4R19 : s4.reg (pReg 19) = .nil := by simp [s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs3R19]
    have hs4Sz : s4.size = s.size + 4 := hs3Sz
    have hrun5 : (Routine.branch (.equal (pReg 1) (pReg 19))
        ((assign (.constant 1 (pReg 14))).code (pReg 17))
        ((assign (.clear (pReg 14))).code (pReg 17))).Runs s4 t 3 (s.size + 4) := by
      cases hrem with
      | nil =>
        have htest : (Comparison.equal (pReg 1) (pReg 19)).target s4 = some true := by
          simp [Comparison.target, hs4R1, hs4R19]
        have hev5 : (assign (.constant 1 (pReg 14)) : Script PageRegs 12).exec s4 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, t, itemFlag]
        exact (Routine.branch_runs (Q := (assign (.clear (pReg 14))).code (pReg 17)) htest
          ((assign (.constant 1 (pReg 14))).sound (pReg 17) hev5).1).mono
          (by simp [Script.cost, assign]) (by rw [hs4Sz]; simp)
      | cons _ _ _ _ _ _ _ _ _ _ =>
        have htest : (Comparison.equal (pReg 1) (pReg 19)).target s4 = some false := by
          simp [Comparison.target, hs4R1, hs4R19]
        have hev5 : (assign (.clear (pReg 14)) : Script PageRegs 12).exec s4 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, t, itemFlag]
        exact (Routine.branch_runs (P := (assign (.constant 1 (pReg 14))).code (pReg 17)) htest
          ((assign (.clear (pReg 14))).sound (pReg 17) hev5).1).mono
          (by simp [Script.cost, assign]) (by rw [hs4Sz]; simp)
    have hrunAll : buildTipsStep12.Runs s t 130 (s.size + 4) :=
      (Routine.seq_runs (pReg 17) hrun1
        (Routine.seq_runs (pReg 17) hrunTip'
          (Routine.seq_runs (pReg 17) hrunApp'
            (Routine.seq_runs (pReg 17) hrun4 hrun5)))).mono (by omega) (by omega)
    exact ⟨t, pg', outWorkRows', (nd :: hiA :: loA :: arenaList), stRow', outHead', nextW, w, nd,
      {nd, loA, hiA}, hrunAll, hs3Sz, hs3Heap4, hstNotW', hstNotP', hdisWP'', hdisWF', hdisPF',
      hpg'Keys, hndAr', hspAr', houtKeys', hwl',
      by ext x; simp [hcov]; tauto,
      hrem, hst'1, hst'2, hst'3',
      by simp [t, Store.put],
      by simp [t, s4, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 14),
        pReg_ne (by decide : (15 : Fin 20) ≠ 1), hs3R15, hs2R15, Arena.front],
      by simp [t, s4, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 14),
        pReg_ne (by decide : (18 : Fin 20) ≠ 1), hs3R18],
      by simp [t, s4, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
        pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs3R19]⟩

private theorem buildTipsLoop12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets restFrame : Rows 12} {stAddr : ℕ}
    (rem : List (RecordKeys.Item α)) :
    ∀ {pg outWorkRows : Rows 12} {stRow : Fin 12 → Word}
      {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
      {outHead curW : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
      {arenaList remAddrs : List ℕ}
      (s : Store PageRegs 12),
      s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)) →
      stAddr ∉ outWorkRows → stAddr ∉ pg → stAddr ∉ restFrame →
      outWorkRows.Disjoint pg → outWorkRows.Disjoint restFrame → pg.Disjoint restFrame →
      pg.keys = arenaList.toFinset → arenaList.Nodup →
      Arena.SpineAt (F := 10) 10 pg arenaList →
      outWorkRows.keys = outCells.toFinset →
      WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet →
      outSet = arenaList.toFinset →
      ItemOwned12 childAddr tickets restFrame rem curW remAddrs →
      stRow 1 = outHead → stRow 2 = optTailWord outTail → stRow 3 = curW →
      s.reg (pReg 14) = itemFlag rem →
      s.reg (pReg 15) = Arena.front arenaList .nil →
      s.reg (pReg 18) = .ptr stAddr →
      s.reg (pReg 19) = .nil →
      ∃ (t : Store PageRegs 12) (pg' outWorkRows' : Rows 12) (arenaList' outCells' : List ℕ)
        (stRow' : Fin 12 → Word) (outPs' : List (RecordKeys.Page α × ℕ × Finset ℕ))
        (outHead' : Word) (outTail' : Option ℕ) (outSet' : Finset ℕ),
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) buildTipsStep12).Runs s t
          (135 * rem.length + 1) (s.size + 4 * rem.length) ∧
        t.size = s.size + 4 * rem.length ∧
        t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ restFrame)) ∧
        stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧
        outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint restFrame ∧ pg'.Disjoint restFrame ∧
        pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
        Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
        outWorkRows'.keys = outCells'.toFinset ∧
        WorkList12 childAddr tickets pg' outWorkRows' outPs' outHead' outTail' outCells' outSet' ∧
        outSet' = arenaList'.toFinset ∧
        outPs'.map Prod.fst = outPs.map Prod.fst ++ rem.map RecordKeys.Page.tip ∧
        stRow' 1 = outHead' ∧ stRow' 2 = optTailWord outTail' ∧
        t.reg (pReg 15) = Arena.front arenaList' .nil ∧
        t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  induction rem with
  | nil =>
    intro pg outWorkRows stRow outPs outHead curW outTail outCells outSet arenaList remAddrs
      s hheap hstNotW hstNotP hstNotF hdisWP hdisWF hdisPF hpgKeys hndAr hspAr houtKeys hout hcov
      _ hst1 hst2 _ r14 r15 r18 r19
    have hdone : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
      simp [Comparison.target, r14, r19, itemFlag]
    exact ⟨s, pg, outWorkRows, arenaList, outCells, stRow, outPs, outHead, outTail, outSet,
      (Routine.while_done (reg := pReg 17) (body := buildTipsStep12) hdone).mono (by simp) (by simp),
      by simp, hheap, hstNotW, hstNotP, hdisWP, hdisWF, hdisPF, hpgKeys, hndAr, hspAr,
      houtKeys, hout, hcov, by simp, hst1, hst2, r15, r18, r19⟩
  | cons e rem ih =>
    intro pg outWorkRows stRow outPs outHead curW outTail outCells outSet arenaList remAddrs
      s hheap hstNotW hstNotP hstNotF hdisWP hdisWF hdisPF hpgKeys hndAr hspAr houtKeys hout hcov
      hit hst1 hst2 hst3 r14 r15 r18 r19
    cases hit with
    | @cons _ _ curIt nextW remAddrs' loSrc hiSrc itRow hlkItF hit0 hit1 hit2 hit10 hloF hhiF hfr hrem =>
      have hitFull : ItemOwned12 childAddr tickets restFrame (e :: rem) (.ptr curIt) (curIt :: remAddrs') :=
        .cons itRow hlkItF hit0 hit1 hit2 hit10 hloF hhiF hfr hrem
      have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
        simp [Comparison.target, r14, r19, itemFlag]
      obtain ⟨u, pg1, outWork1, arena1, stRow1, outHead1, nextW1, w1, nd1, pSet1,
          hstep, huSz, hheap1, hstNotW1, hstNotP1, hdisWP1, hdisWF1, hdisPF1,
          hpgKeys1, hndAr1, hspAr1, houtKeys1, hout1, hcov1, hrem1, hst1_1, hst2_1, hst3_1,
          huR14, huR15, huR18, huR19⟩ :=
        buildTipsStep12_runs s hheap hstNotW hstNotP hstNotF hdisWP hdisWF hdisPF
          hpgKeys hndAr hspAr houtKeys hout hcov hitFull hst1 hst2 hst3 r15 r18 r19
      obtain ⟨t, pg', outWork', arena', outCells', stRow', outPs', outHead', outTail', outSet',
          hrest, htSz, hheap', hstNotW', hstNotP', hdisWP', hdisWF', hdisPF',
          hpgKeys', hndAr', hspAr', houtKeys', hout', hcov', hmap', hst1', hst2',
          htR15, htR18, htR19⟩ :=
        ih u hheap1 hstNotW1 hstNotP1 hstNotF hdisWP1 hdisWF1 hdisPF1
          hpgKeys1 hndAr1 hspAr1 houtKeys1 hout1 hcov1 hrem1 hst1_1 (by simpa [optTailWord] using hst2_1)
          hst3_1 huR14 huR15 huR18 huR19
      have hcomb : (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) buildTipsStep12).Runs s t
          (135 * (e :: rem).length + 1) (s.size + 4 * (e :: rem).length) :=
        (Routine.while_step hgo hstep hrest).mono
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons, huSz]; omega)
      refine ⟨t, pg', outWork', arena', outCells', stRow', outPs', outHead', outTail', outSet',
        hcomb, by simp only [List.length_cons]; omega, hheap', hstNotW', hstNotP',
        hdisWP', hdisWF', hdisPF', hpgKeys', hndAr', hspAr', houtKeys', hout', hcov', ?_,
        hst1', hst2', htR15, htR18, htR19⟩
      rw [hmap']; simp [List.append_assoc]

private theorem buildTips12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets restFrame : Rows 12} {stAddr itHead : ℕ} {stRow : Fin 12 → Word}
    {xs : List (RecordKeys.Item α)} {itAddrs : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ restFrame)
    (hstNotF : stAddr ∉ restFrame)
    (hit : ItemOwned12 childAddr tickets restFrame xs (.ptr itHead) itAddrs)
    (r0 : s.reg (pReg 0) = .ptr itHead)
    (r15 : s.reg (pReg 15) = .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg workRows : Rows 12) (arenaList workCells : List ℕ)
      (stRow' : Fin 12 → Word) (ps : List (RecordKeys.Page α × ℕ × Finset ℕ))
      (workHead : Word) (workTail : Option ℕ) (workSet : Finset ℕ),
      buildTips12.Runs s t (135 * xs.length + 20) (s.size + 4 * xs.length) ∧
      t.size = s.size + 4 * xs.length ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (workRows ∪ (pg ∪ restFrame)) ∧
      stAddr ∉ workRows ∧ stAddr ∉ pg ∧
      workRows.Disjoint pg ∧ workRows.Disjoint restFrame ∧ pg.Disjoint restFrame ∧
      pg.keys = arenaList.toFinset ∧ arenaList.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg arenaList ∧
      workRows.keys = workCells.toFinset ∧
      WorkList12 childAddr tickets pg workRows ps workHead workTail workCells workSet ∧
      workSet = arenaList.toFinset ∧
      ps.map Prod.fst = xs.map RecordKeys.Page.tip ∧
      stRow' 0 = workHead ∧
      t.reg (pReg 15) = Arena.front arenaList .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  have hflagXs : itemFlag xs = .nil := by cases hit; rfl
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  -- 1. init st[3]:=itHead, st[1]:=.nil, st[2]:=.nil, pReg 14:=.nil
  let stRow1 : Fin 12 → Word :=
    Function.update (Function.update (Function.update stRow 3 (.ptr itHead)) 1 .nil) 2 .nil
  let s1 : Store PageRegs 12 := ⟨Function.update s.reg (pReg 14) .nil, s.heap.insert stAddr stRow1⟩
  have hev1 : (ops [.write (pReg 18) 3 (pReg 0), .write (pReg 18) 1 (pReg 19),
      .write (pReg 18) 2 (pReg 19), .assignment (.clear (pReg 14))] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r18, r0, r19, hlkSt,
      Finmap.insert_insert, s1, stRow1]
  have hrun1 : ((ops [.write (pReg 18) 3 (pReg 0), .write (pReg 18) 1 (pReg 19),
      .write (pReg 18) 2 (pReg 19), .assignment (.clear (pReg 14))] : Script PageRegs 12).code (pReg 17)).Runs s s1 8 s.size :=
    ((ops [.write (pReg 18) 3 (pReg 0), .write (pReg 18) 1 (pReg 19),
      .write (pReg 18) 2 (pReg 19), .assignment (.clear (pReg 14))] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hstInS : stAddr ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt)
  have hs1Sz : s1.size = s.size := by
    change (s.heap.insert stAddr stRow1).keys.card = s.heap.keys.card
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstInS]
  have hs1Heap : s1.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ ((∅ : Rows 12) ∪ ((∅ : Rows 12) ∪ restFrame)) := by
    change s.heap.insert stAddr stRow1 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot1 : k ∉ (∅ : Rows 12).insert stAddr stRow1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot1, Finmap.lookup_union_right hnot0]
      simp
  -- 2. loop
  obtain ⟨s2, pg, workRows, arenaList, workCells, stRow2, ps, workHead, workTail, workSet,
      hrunLoop, hs2Sz0, hs2Heap, hstNotW, hstNotP, hdisWP, hdisWF, hdisPF,
      hpgKeys, hndAr, hspAr, hwkKeys, hwl, hcov, hmap, hst2_1, _, hs2R15, hs2R18, hs2R19⟩ :=
    buildTipsLoop12_runs xs s1 hs1Heap Finmap.notMem_empty Finmap.notMem_empty hstNotF
      (fun _ h => (Finmap.notMem_empty h).elim)
      (fun _ h => (Finmap.notMem_empty h).elim)
      (fun _ h => (Finmap.notMem_empty h).elim)
      (by simp) List.nodup_nil trivial (by simp) .nil (by simp) hit
      (by simp [stRow1]) (by simp [stRow1, optTailWord]) (by simp [stRow1])
      (by simp [s1, hflagXs])
      (by simp [s1, pReg_ne (by decide : (15 : Fin 20) ≠ 14), r15, Arena.front])
      (by simp [s1, pReg_ne (by decide : (18 : Fin 20) ≠ 14), r18])
      (by simp [s1, pReg_ne (by decide : (19 : Fin 20) ≠ 14), r19])
  have hs2Sz : s2.size = s.size + 4 * xs.length := by rw [hs2Sz0, hs1Sz]
  -- 3. read st[1]->pReg 0, write st[0]:=pReg 0
  have hlkSt2 : s2.heap.lookup stAddr = some stRow2 := by
    rw [hs2Heap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let stRow' := Function.update stRow2 0 workHead
  let t : Store PageRegs 12 := ⟨Function.update s2.reg (pReg 0) workHead, s2.heap.insert stAddr stRow'⟩
  have hev3 : (ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).exec s2 = some t := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs2R18, hlkSt2, hst2_1, t, stRow',
      pReg_ne (by decide : (18 : Fin 20) ≠ 0)]
  have hrun3 : ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).code (pReg 17)).Runs
      s2 t 4 (s.size + 4 * xs.length) :=
    ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).sound (pReg 17) hev3).1.mono
      (by simp [Script.cost, ops]) (by rw [hs2Sz])
  have hstIn2 : stAddr ∈ s2.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt2)
  have htSz : t.size = s.size + 4 * xs.length := by
    change (s2.heap.insert stAddr stRow').keys.card = s.size + 4 * xs.length
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstIn2]; exact hs2Sz
  have htHeap : t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (workRows ∪ (pg ∪ restFrame)) := by
    change s2.heap.insert stAddr stRow' = _
    rw [hs2Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot' : k ∉ (∅ : Rows 12).insert stAddr stRow' := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot2 : k ∉ (∅ : Rows 12).insert stAddr stRow2 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot', Finmap.lookup_union_right hnot2]
  have hrunAll : buildTips12.Runs s t (135 * xs.length + 20) (s.size + 4 * xs.length) :=
    (Routine.seq_runs (pReg 17) hrun1 (Routine.seq_runs (pReg 17) hrunLoop hrun3)).mono
      (by omega) (by rw [hs1Sz]; omega)
  exact ⟨t, pg, workRows, arenaList, workCells, stRow', ps, workHead, workTail, workSet,
    hrunAll, htSz, htHeap, hstNotW, hstNotP, hdisWP, hdisWF, hdisPF,
    hpgKeys, hndAr, hspAr, hwkKeys, hwl, hcov, by simpa using hmap,
    by simp [stRow'],
    by simp [t, pReg_ne (by decide : (15 : Fin 20) ≠ 0), hs2R15],
    by simp [t, pReg_ne (by decide : (18 : Fin 20) ≠ 0), hs2R18],
    by simp [t, pReg_ne (by decide : (19 : Fin 20) ≠ 0), hs2R19]⟩

private def workFlag {α : Type*} : List α → Word
  | [] => .scalar 1
  | _ :: _ => .nil

private theorem WorkList12.pop_head {α} {childAddr : α → ℕ} {tickets pg workRows : Rows 12}
    {p nd pSet remPs c tail cRest uSet}
    (hw : WorkList12 childAddr tickets pg workRows ((p, nd, pSet) :: remPs) (.ptr c) tail (c :: cRest) uSet) :
    ∃ (row : Fin 12 → Word) (nextW : Word) (remTail : Option ℕ) (remSet : Finset ℕ),
      workRows.lookup c = some row ∧ row 0 = .ptr nd ∧ row 1 = nextW ∧
      PageTree childAddr tickets pg p nd pSet ∧ pSet ⊆ pg.keys ∧
      c ∉ cRest ∧ Disjoint pSet remSet ∧ uSet = pSet ∪ remSet ∧
      WorkList12 childAddr tickets pg (workRows.erase c) remPs nextW remTail cRest remSet ∧
      (remPs = [] → nextW = .nil) ∧ (remPs ≠ [] → ∃ c2, nextW = .ptr c2) := by
  cases hw with
  | single row lk h0 h1 ht hsub =>
    exact ⟨row, .nil, none, ∅, lk, h0, h1, ht, hsub, List.not_mem_nil,
      Finset.disjoint_empty_right _, (Finset.union_empty _).symm, .nil,
      fun _ => rfl, fun h => (h rfl).elim⟩
  | @cons _ _ _ _ _ next tail' _ uSet' row lk h0 h1 ht hsub hfr hdis htail =>
    have hremNe : remPs ≠ [] := by cases htail <;> simp
    refine ⟨row, .ptr next, some tail', uSet', lk, h0, h1, ht, hsub, hfr, hdis, rfl, ?_,
      fun h => (hremNe h).elim, fun _ => ⟨next, rfl⟩⟩
    exact htail.mono_work fun x hx =>
      Finmap.lookup_erase_ne (fun eq => hfr (eq ▸ hx))

private theorem rows_keys_erase_cons {m : Rows 12} {c : ℕ} {cs : List ℕ}
    (hkeys : m.keys = (c :: cs).toFinset) (hfr : c ∉ cs) :
    (m.erase c).keys = cs.toFinset := by
  ext x
  simp only [Finmap.mem_keys, Finmap.mem_erase, List.mem_toFinset]
  constructor
  · rintro ⟨hne, hm⟩
    have hx := List.mem_toFinset.mp (hkeys ▸ Finmap.mem_keys.mpr hm)
    rcases List.mem_cons.mp hx with rfl | h
    · exact (hne rfl).elim
    · exact h
  · intro hx
    refine ⟨fun eq => hfr (eq ▸ hx), ?_⟩
    exact Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx))

private theorem heap5_erase_in {stAddr c : ℕ} {stRow : Fin 12 → Word}
    {outWorkRows pg inWorkRows restFrame : Rows 12}
    (hcNeSt : c ≠ stAddr) (hcNotOut : c ∉ outWorkRows) (hcNotPg : c ∉ pg) (hcNotF : c ∉ restFrame) :
    (((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame)))).erase c =
      ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows.erase c ∪ restFrame))) := by
  apply Finmap.ext_lookup; intro k
  by_cases hk : k = c
  · subst k
    have hnotSt : c ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hcNeSt Finmap.notMem_empty
    rw [Finmap.lookup_erase, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_right hcNotOut,
      Finmap.lookup_union_right hcNotPg, Finmap.lookup_union_right (fun m => (Finmap.mem_erase.mp m).1 rfl),
      Finmap.lookup_eq_none.mpr hcNotF]
  · rw [Finmap.lookup_erase_ne hk]
    by_cases hs : k ∈ (∅ : Rows 12).insert stAddr stRow
    · rw [Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
    · rw [Finmap.lookup_union_right hs, Finmap.lookup_union_right hs]
      by_cases ho : k ∈ outWorkRows
      · rw [Finmap.lookup_union_left ho, Finmap.lookup_union_left ho]
      · rw [Finmap.lookup_union_right ho, Finmap.lookup_union_right ho]
        by_cases hp : k ∈ pg
        · rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
        · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hp]
          by_cases hi : k ∈ inWorkRows
          · rw [Finmap.lookup_union_left hi,
              Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨hk, hi⟩),
              Finmap.lookup_erase_ne hk]
          · have hi' : k ∉ inWorkRows.erase c := fun m => hi (Finmap.mem_erase.mp m).2
            rw [Finmap.lookup_union_right hi, Finmap.lookup_union_right hi']

private theorem pairPopFirst12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows inWorkRows restFrame : Rows 12}
    {stAddr c1 : ℕ} {stRow : Fin 12 → Word}
    {p1 : RecordKeys.Page α} {nd1 : ℕ} {p1Set : Finset ℕ}
    {remPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {inTail : Option ℕ} {cRest : List ℕ} {inSet : Finset ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))))
    (hstNotI : stAddr ∉ inWorkRows)
    (hdisOI : outWorkRows.Disjoint inWorkRows) (hdisPI : pg.Disjoint inWorkRows) (hdisIF : inWorkRows.Disjoint restFrame)
    (hinKeys : inWorkRows.keys = (c1 :: cRest).toFinset)
    (hin : WorkList12 childAddr tickets pg inWorkRows ((p1, nd1, p1Set) :: remPs) (.ptr c1) inTail (c1 :: cRest) inSet)
    (hst0 : stRow 0 = .ptr c1)
    (r15 : s.reg (pReg 15) = s.reg (pReg 15))
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (nextW : Word) (remTail : Option ℕ) (remSet : Finset ℕ),
      pairPopFirst12.Runs s t 8 s.size ∧
      t.size + 1 = s.size ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows.erase c1 ∪ restFrame))) ∧
      stAddr ∉ inWorkRows.erase c1 ∧
      outWorkRows.Disjoint (inWorkRows.erase c1) ∧ pg.Disjoint (inWorkRows.erase c1) ∧
      (inWorkRows.erase c1).Disjoint restFrame ∧
      (inWorkRows.erase c1).keys = cRest.toFinset ∧
      PageTree childAddr tickets pg p1 nd1 p1Set ∧ p1Set ⊆ pg.keys ∧
      Disjoint p1Set remSet ∧ inSet = p1Set ∪ remSet ∧
      WorkList12 childAddr tickets pg (inWorkRows.erase c1) remPs nextW remTail cRest remSet ∧
      (remPs = [] → nextW = .nil) ∧ (remPs ≠ [] → ∃ c2, nextW = .ptr c2) ∧
      t.reg (pReg 0) = .ptr nd1 ∧ t.reg (pReg 3) = nextW ∧
      t.reg (pReg 15) = s.reg (pReg 15) ∧ t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  have _ := r15
  obtain ⟨row1, nextW, remTail, remSet, hlkI, h0, h1, hpt1, hsub1, hfr1, hdis1, huEq, hwlRem, hnil, hcons⟩ :=
    hin.pop_head
  have hc1InI : c1 ∈ inWorkRows := Finmap.mem_of_lookup_eq_some hlkI
  have hc1NeSt : c1 ≠ stAddr := fun eq => hstNotI (eq ▸ hc1InI)
  have hc1NotO : c1 ∉ outWorkRows := fun m => hdisOI c1 m hc1InI
  have hc1NotP : c1 ∉ pg := fun m => hdisPI c1 m hc1InI
  have hc1NotF : c1 ∉ restFrame := fun m => hdisIF c1 hc1InI m
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  have hlkC1 : s.heap.lookup c1 = some row1 := by
    have hnotSt : c1 ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hc1NeSt Finmap.notMem_empty
    rw [hheap, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_right hc1NotO,
      Finmap.lookup_union_right hc1NotP, Finmap.lookup_union_left hc1InI, hlkI]
  let s1 : Store PageRegs 12 :=
    ((s.put (pReg 2) (.ptr c1)).put (pReg 0) (.ptr nd1)).put (pReg 3) nextW
  have hev1 : (ops [.read (pReg 18) 0 (pReg 2), .read (pReg 2) 0 (pReg 0),
      .read (pReg 2) 1 (pReg 3)] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, r18, hlkSt, hst0, hlkC1, h0, h1, s1,
      pReg_ne (by decide : (2 : Fin 20) ≠ 0)]
  have hrun1 : ((ops [.read (pReg 18) 0 (pReg 2), .read (pReg 2) 0 (pReg 0),
      .read (pReg 2) 1 (pReg 3)] : Script PageRegs 12).code (pReg 17)).Runs s s1 6 s.size :=
    ((ops [.read (pReg 18) 0 (pReg 2), .read (pReg 2) 0 (pReg 0),
      .read (pReg 2) 1 (pReg 3)] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hs1R2 : s1.reg (pReg 2) = .ptr c1 := by
    simp [s1, Store.put, pReg_ne (by decide : (2 : Fin 20) ≠ 3), pReg_ne (by decide : (2 : Fin 20) ≠ 0)]
  have hrun2 := DCH.Unified.Barrier.freeReg_runs s1 (pReg 2) hs1R2 (Finmap.mem_of_lookup_eq_some hlkC1)
  let t : Store PageRegs 12 := ⟨s1.reg, s1.heap.erase c1⟩
  have hrunAll : pairPopFirst12.Runs s t 8 s.size :=
    (Routine.seq_runs (pReg 17) hrun1 hrun2).mono (by omega) (by change max s.size s.size ≤ s.size; simp)
  have hc1InS : c1 ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkC1)
  have htSz : t.size + 1 = s.size := by
    change (s.heap.erase c1).keys.card + 1 = s.heap.keys.card
    have hkeys : (s.heap.erase c1).keys = s.heap.keys.erase c1 := by
      ext k; simp [Finmap.mem_keys]
    rw [hkeys, Finset.card_erase_add_one hc1InS]
  have htHeap : t.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows.erase c1 ∪ restFrame))) := by
    change s.heap.erase c1 = _
    rw [hheap]
    exact heap5_erase_in hc1NeSt hc1NotO hc1NotP hc1NotF
  exact ⟨t, nextW, remTail, remSet, hrunAll, htSz, htHeap,
    fun m => hstNotI (Finmap.mem_erase.mp m).2,
    fun k ha hb => hdisOI k ha (Finmap.mem_erase.mp hb).2,
    fun k ha hb => hdisPI k ha (Finmap.mem_erase.mp hb).2,
    fun k ha hb => hdisIF k (Finmap.mem_erase.mp ha).2 hb,
    rows_keys_erase_cons hinKeys hfr1, hpt1, hsub1, hdis1, huEq, hwlRem, hnil, hcons,
    by simp [t, s1, Store.put, pReg_ne (by decide : (0 : Fin 20) ≠ 3)],
    by simp [t, s1, Store.put],
    by simp [t, s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 3),
      pReg_ne (by decide : (15 : Fin 20) ≠ 0), pReg_ne (by decide : (15 : Fin 20) ≠ 2)],
    by simp [t, s1, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 3),
      pReg_ne (by decide : (18 : Fin 20) ≠ 0), pReg_ne (by decide : (18 : Fin 20) ≠ 2), r18],
    by simp [t, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 3),
      pReg_ne (by decide : (19 : Fin 20) ≠ 0), pReg_ne (by decide : (19 : Fin 20) ≠ 2), r19]⟩

private theorem pairOneBranch12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows restFrame : Rows 12}
    {stAddr : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {p1 : RecordKeys.Page α} {nd1 : ℕ} {p1Set : Finset ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)))
    (hstNotO : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotF : stAddr ∉ restFrame)
    (hdisOP : outWorkRows.Disjoint pg) (hdisOF : outWorkRows.Disjoint restFrame)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail)
    (hp1 : PageTree childAddr tickets pg p1 nd1 p1Set) (hp1Sub : p1Set ⊆ pg.keys)
    (hdisP1 : Disjoint p1Set outSet)
    (r0 : s.reg (pReg 0) = .ptr nd1)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (outWorkRows' : Rows 12) (w : ℕ) (stRow' : Fin 12 → Word) (outHead' : Word),
      pairOneBranch12.Runs s t 25 (s.size + 1) ∧
      t.size = s.size + 1 ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg ∪ restFrame)) ∧
      stAddr ∉ outWorkRows' ∧ outWorkRows'.Disjoint pg ∧ outWorkRows'.Disjoint restFrame ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      WorkList12 childAddr tickets pg outWorkRows' (outPs ++ [(p1, nd1, p1Set)]) outHead' (some w) (outCells ++ [w]) (outSet ∪ p1Set) ∧
      stRow' 0 = .nil ∧ stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧
      t.reg (pReg 15) = s.reg (pReg 15) ∧ t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let stRow1 := Function.update stRow 0 .nil
  let s1 : Store PageRegs 12 := ⟨s.reg, s.heap.insert stAddr stRow1⟩
  have hev1 : (Script.atom (.write (pReg 18) 0 (pReg 19)) : Script PageRegs 12).exec s = some s1 := by
    simp [Script.exec, Atom.exec, r18, r19, hlkSt, s1, stRow1]
  have hrun1 : ((Script.atom (.write (pReg 18) 0 (pReg 19)) : Script PageRegs 12).code (pReg 17)).Runs s s1 2 s.size :=
    ((Script.atom (.write (pReg 18) 0 (pReg 19)) : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost]) le_rfl
  have hstInS : stAddr ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt)
  have hs1Sz : s1.size = s.size := by
    change (s.heap.insert stAddr stRow1).keys.card = s.heap.keys.card
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstInS]
  have hs1Heap : s1.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg ∪ restFrame)) := by
    change s.heap.insert stAddr stRow1 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot1 : k ∉ (∅ : Rows 12).insert stAddr stRow1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot1, Finmap.lookup_union_right hnot0]
  obtain ⟨t, outWorkRows', w, stRow', outHead', hrun2, htSz0, _, _, _, _,
      htHeap, hdisOP', hdisOF', hstNotO', houtKeys', hwl', hst'0, hst'1, hst'2, _, htR15, htR18, htR19⟩ :=
    appendWorkCell12_runs s1 hs1Heap hstNotO hstNotP hstNotF hdisOP hdisOF houtKeys hout
      (by simp [stRow1, hst1]) (by simp [stRow1, hst2]) hp1 hp1Sub hdisP1 r0 r18 r19
  exact ⟨t, outWorkRows', w, stRow', outHead',
    (Routine.seq_runs (pReg 17) hrun1 hrun2).mono (by omega) (by rw [hs1Sz]; omega),
    by rw [htSz0, hs1Sz], htHeap, hstNotO', hdisOP', hdisOF', houtKeys', hwl',
    by rw [hst'0]; simp [stRow1], hst'1, hst'2, htR15, htR18, htR19⟩

private theorem pairTwoBranch12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows inWorkRows restFrame : Rows 12}
    {stAddr c2 : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {p1 p2 : RecordKeys.Page α} {nd1 nd2 : ℕ} {p1Set p2Set : Finset ℕ}
    {remPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {inTail : Option ℕ} {cRest : List ℕ} {inSet : Finset ℕ}
    {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))))
    (hstNotO : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotI : stAddr ∉ inWorkRows) (hstNotF : stAddr ∉ restFrame)
    (hdisOP : outWorkRows.Disjoint pg) (hdisOI : outWorkRows.Disjoint inWorkRows) (hdisOF : outWorkRows.Disjoint restFrame)
    (hdisPI : pg.Disjoint inWorkRows) (hdisPF : pg.Disjoint restFrame) (hdisIF : inWorkRows.Disjoint restFrame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hinKeys : inWorkRows.keys = (c2 :: cRest).toFinset)
    (hin : WorkList12 childAddr tickets pg inWorkRows ((p2, nd2, p2Set) :: remPs) (.ptr c2) inTail (c2 :: cRest) inSet)
    (hp1 : PageTree childAddr tickets pg p1 nd1 p1Set) (hp1Sub : p1Set ⊆ pg.keys)
    (hdis1O : Disjoint p1Set outSet) (hdis1I : Disjoint p1Set inSet) (hdisOI_set : Disjoint outSet inSet)
    (hcov : (outSet ∪ p1Set) ∪ inSet = arenaList.toFinset)
    (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail)
    (r0 : s.reg (pReg 0) = .ptr nd1)
    (r3 : s.reg (pReg 3) = .ptr c2)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' outWorkRows' : Rows 12) (arenaList' : List ℕ)
      (stRow' : Fin 12 → Word) (outHead' nextW : Word) (w nd : ℕ)
      (remTail : Option ℕ) (fSet remSet : Finset ℕ),
      pairTwoBranch12.Runs s t 255 (s.size + 5) ∧
      t.size = s.size + 5 ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ (inWorkRows.erase c2 ∪ restFrame))) ∧
      stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧ stAddr ∉ inWorkRows.erase c2 ∧
      outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint (inWorkRows.erase c2) ∧ outWorkRows'.Disjoint restFrame ∧
      pg'.Disjoint (inWorkRows.erase c2) ∧ pg'.Disjoint restFrame ∧ (inWorkRows.erase c2).Disjoint restFrame ∧
      pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      (inWorkRows.erase c2).keys = cRest.toFinset ∧
      WorkList12 childAddr tickets pg' outWorkRows'
        (outPs ++ [(RecordKeys.Page.link p1 p2, nd, fSet)]) outHead' (some w) (outCells ++ [w]) (outSet ∪ fSet) ∧
      WorkList12 childAddr tickets pg' (inWorkRows.erase c2) remPs nextW remTail cRest remSet ∧
      Disjoint (outSet ∪ fSet) remSet ∧
      (outSet ∪ fSet) ∪ remSet = arenaList'.toFinset ∧
      (remPs = [] → nextW = .nil) ∧ (remPs ≠ [] → ∃ c3, nextW = .ptr c3) ∧
      stRow' 0 = nextW ∧ stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧
      t.reg (pReg 15) = Arena.front arenaList' .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  obtain ⟨row2, nextW, remTail, remSet, hlkI, h0, h1, hpt2, hsub2, hfr2, hdis2, huEq, hwlRem, hnil, hcons⟩ :=
    hin.pop_head
  have hc2InI : c2 ∈ inWorkRows := Finmap.mem_of_lookup_eq_some hlkI
  have hc2NeSt : c2 ≠ stAddr := fun eq => hstNotI (eq ▸ hc2InI)
  have hc2NotO : c2 ∉ outWorkRows := fun m => hdisOI c2 m hc2InI
  have hc2NotP : c2 ∉ pg := fun m => hdisPI c2 m hc2InI
  have hc2NotF : c2 ∉ restFrame := fun m => hdisIF c2 hc2InI m
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  have hlkC2 : s.heap.lookup c2 = some row2 := by
    have hnotSt : c2 ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hc2NeSt Finmap.notMem_empty
    rw [hheap, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_right hc2NotO,
      Finmap.lookup_union_right hc2NotP, Finmap.lookup_union_left hc2InI, hlkI]
  -- 1. read c2[0]->pReg 1, c2[1]->pReg 4, write st[0]:=pReg 4
  let stRow1 := Function.update stRow 0 nextW
  let s1 : Store PageRegs 12 :=
    ⟨Function.update (Function.update s.reg (pReg 1) (.ptr nd2)) (pReg 4) nextW,
      s.heap.insert stAddr stRow1⟩
  have hev1 : (ops [.read (pReg 3) 0 (pReg 1), .read (pReg 3) 1 (pReg 4),
      .write (pReg 18) 0 (pReg 4)] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, r3, r18, hlkC2, h0, h1, hlkSt, s1, stRow1,
      pReg_ne (by decide : (3 : Fin 20) ≠ 1), pReg_ne (by decide : (18 : Fin 20) ≠ 1),
      pReg_ne (by decide : (18 : Fin 20) ≠ 4)]
  have hrun1 : ((ops [.read (pReg 3) 0 (pReg 1), .read (pReg 3) 1 (pReg 4),
      .write (pReg 18) 0 (pReg 4)] : Script PageRegs 12).code (pReg 17)).Runs s s1 6 s.size :=
    ((ops [.read (pReg 3) 0 (pReg 1), .read (pReg 3) 1 (pReg 4),
      .write (pReg 18) 0 (pReg 4)] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hstInS : stAddr ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt)
  have hs1Sz : s1.size = s.size := by
    change (s.heap.insert stAddr stRow1).keys.card = s.heap.keys.card
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstInS]
  have hs1Heap5 : s1.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))) := by
    change s.heap.insert stAddr stRow1 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot1 : k ∉ (∅ : Rows 12).insert stAddr stRow1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot1, Finmap.lookup_union_right hnot0]
  -- 2. free c2 (pReg 3)
  have hc2In1 : c2 ∈ s1.heap.keys := by
    change c2 ∈ (s.heap.insert stAddr stRow1).keys
    rw [rows_keys_insert_eq]
    exact Finset.mem_insert_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkC2))
  have hs1R3 : s1.reg (pReg 3) = .ptr c2 := by
    simp [s1, pReg_ne (by decide : (3 : Fin 20) ≠ 4), pReg_ne (by decide : (3 : Fin 20) ≠ 1), r3]
  have hrun2 := DCH.Unified.Barrier.freeReg_runs s1 (pReg 3) hs1R3 (Finmap.mem_keys.mp hc2In1)
  let s2 : Store PageRegs 12 := ⟨s1.reg, s1.heap.erase c2⟩
  have hrun2' : (Barrier.freeReg (pReg 3)).Runs s1 s2 1 s.size := hrun2.mono le_rfl (by rw [hs1Sz])
  have hs2Sz : s2.size + 1 = s.size := by
    change (s1.heap.erase c2).keys.card + 1 = s.size
    have hkeys : (s1.heap.erase c2).keys = s1.heap.keys.erase c2 := by
      ext k; simp [Finmap.mem_keys]
    rw [hkeys, Finset.card_erase_add_one hc2In1]; exact hs1Sz
  let inWork' := inWorkRows.erase c2
  have hs2Heap5 : s2.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg ∪ (inWork' ∪ restFrame))) := by
    change s1.heap.erase c2 = _
    rw [hs1Heap5]
    exact heap5_erase_in hc2NeSt hc2NotO hc2NotP hc2NotF
  -- 3. makeFork12
  let stRows1 : Rows 12 := (∅ : Rows 12).insert stAddr stRow1
  have hdisSP1 : stRows1.Disjoint pg := fun k ha hb =>
    (Finmap.mem_insert.mp ha).elim (fun eq => hstNotP (eq ▸ hb)) Finmap.notMem_empty
  have hdisPI' : pg.Disjoint inWork' := fun k ha hb => hdisPI k ha (Finmap.mem_erase.mp hb).2
  have hdisPF_in : pg.Disjoint (inWork' ∪ restFrame) := fun k ha hb =>
    (Finmap.mem_union.mp hb).elim (hdisPI' k ha) (hdisPF k ha)
  obtain ⟨hs2HeapPg, hdisPgFrame⟩ := heap4_to_pg hdisSP1 hdisOP hdisPF_in
  have hs2Heap : s2.heap = pg ∪ (stRows1 ∪ (outWorkRows ∪ (inWork' ∪ restFrame))) := hs2Heap5.trans hs2HeapPg
  have hstNotI' : stAddr ∉ inWork' := fun m => hstNotI (Finmap.mem_erase.mp m).2
  have hdisOI' : outWorkRows.Disjoint inWork' := fun k ha hb => hdisOI k ha (Finmap.mem_erase.mp hb).2
  have hdisIF' : inWork'.Disjoint restFrame := fun k ha hb => hdisIF k (Finmap.mem_erase.mp ha).2 hb
  have htkS2 : ∀ i r, tickets.lookup i = some r → (pg ∪ (stRows1 ∪ (outWorkRows ∪ (inWork' ∪ restFrame)))).lookup i = some r := by
    intro i r hi
    have hrf := htkF i r hi
    have hm : i ∈ restFrame := Finmap.mem_of_lookup_eq_some hrf
    rw [← hs2HeapPg]
    have h1 : i ∉ stRows1 := fun m => (Finmap.mem_insert.mp m).elim (fun eq => hstNotF (eq ▸ hm)) Finmap.notMem_empty
    have h2 : i ∉ outWorkRows := fun m => hdisOF i m hm
    have h3 : i ∉ pg := fun m => hdisPF i m hm
    have h4 : i ∉ inWork' := fun m => hdisIF' i m hm
    rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h2,
      Finmap.lookup_union_right h3, Finmap.lookup_union_right h4, hrf]
  have hdis12 : Disjoint p1Set p2Set := Disjoint.mono_right (by rw [huEq]; exact Finset.subset_union_left) hdis1I
  obtain ⟨s3, pg', nd, loA, hiA, aA, bA, hrunFork, hs3HeapPg, hdisPg'Frame, hpg'Keys, hndAr', hspAr',
      hptFork, hdisNewAr, hpgKeep, hs3R0, hs3R15, hs3R18, hs3R19⟩ :=
    makeFork12_runs s2 hs2Heap hdisPgFrame hpgKeys hndAr hspAr rfl htkS2 hp1 hpt2 hdis12 hp1Sub hsub2
      (by simp [s2, s1, pReg_ne (by decide : (0 : Fin 20) ≠ 4), pReg_ne (by decide : (0 : Fin 20) ≠ 1), r0])
      (by simp [s2, s1, pReg_ne (by decide : (1 : Fin 20) ≠ 4)])
      (by simp [s2, s1, pReg_ne (by decide : (15 : Fin 20) ≠ 4), pReg_ne (by decide : (15 : Fin 20) ≠ 1), r15])
      (by simp [s2, s1, pReg_ne (by decide : (19 : Fin 20) ≠ 4), pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19])
  have hs3R18' : s3.reg (pReg 18) = .ptr stAddr := by
    rw [hs3R18]; simp [s2, s1, pReg_ne (by decide : (18 : Fin 20) ≠ 4), pReg_ne (by decide : (18 : Fin 20) ≠ 1), r18]
  obtain ⟨hstNotP', hdisOP', hdisPF_in', hreassoc3⟩ := heap4_from_pg hdisPg'Frame
  have hs3Heap5 : s3.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ (outWorkRows ∪ (pg' ∪ (inWork' ∪ restFrame))) :=
    hs3HeapPg.trans hreassoc3
  have hdisP'I' : pg'.Disjoint inWork' := fun k ha hb => hdisPF_in' k ha (Finmap.mem_union.mpr (.inl hb))
  have hdisP'F : pg'.Disjoint restFrame := fun k ha hb => hdisPF_in' k ha (Finmap.mem_union.mpr (.inr hb))
  have hs3Sz : s3.size = s.size + 4 := by
    have h1 : s2.size = pg.keys.card + (stRows1 ∪ (outWorkRows ∪ (inWork' ∪ restFrame))).keys.card := by
      change s2.heap.keys.card = _; rw [hs2Heap, rows_keys_union_card hdisPgFrame]
    have h2 : s3.size = pg'.keys.card + (stRows1 ∪ (outWorkRows ∪ (inWork' ∪ restFrame))).keys.card := by
      change s3.heap.keys.card = _; rw [hs3HeapPg, rows_keys_union_card hdisPg'Frame]
    have hc1 : pg.keys.card = arenaList.length := by rw [hpgKeys, List.toFinset_card_of_nodup hndAr]
    have hc2 : pg'.keys.card = arenaList.length + 5 := by
      rw [hpg'Keys, List.toFinset_card_of_nodup hndAr']; simp
    omega
  have hrunFork' : makeFork12.Runs s2 s3 220 (s.size + 4) := hrunFork.mono le_rfl (by omega)
  -- 4. appendWorkCell12
  let fSet : Finset ℕ := {nd, loA, hiA, aA, bA} ∪ (p1Set ∪ p2Set)
  have hfSub : fSet ⊆ pg'.keys := by
    rw [hpg'Keys]; intro x hx
    rcases Finset.mem_union.mp hx with hnew | hold
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
      rw [List.mem_toFinset]; rcases hnew with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hpgx : x ∈ arenaList.toFinset := hpgKeys ▸ (Finset.union_subset hp1Sub hsub2) hold
      rw [List.mem_toFinset] at hpgx ⊢
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpgx))))
  have hdis2O : Disjoint p2Set outSet :=
    (Disjoint.mono_right (by rw [huEq]; exact Finset.subset_union_left) hdisOI_set).symm
  have hdisFO : Disjoint fSet outSet :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right (hpgKeys ▸ hout.sub_pg) hdisNewAr,
        Finset.disjoint_union_left.mpr ⟨hdis1O, hdis2O⟩⟩
  have hdisStIF : stAddr ∉ (inWork' ∪ restFrame) := fun m => (Finmap.mem_union.mp m).elim hstNotI' hstNotF
  have hdisO_IF : outWorkRows.Disjoint (inWork' ∪ restFrame) := fun k ha hb =>
    (Finmap.mem_union.mp hb).elim (hdisOI' k ha) (hdisOF k ha)
  have hout' : WorkList12 childAddr tickets pg' outWorkRows outPs outHead outTail outCells outSet :=
    hout.mono_pg hpgKeep
  have hwlRem' : WorkList12 childAddr tickets pg' inWork' remPs nextW remTail cRest remSet :=
    hwlRem.mono_pg hpgKeep
  obtain ⟨t, outWorkRows', w, stRow', outHead', hrunApp, htSz0, _, _, _, _,
      htHeap, hdisOP'', hdisO_IF', hstNotO', houtKeys', hwlOut',
      hst'0, hst'1, hst'2, _, htR15, htR18, htR19⟩ :=
    appendWorkCell12_runs s3 hs3Heap5 hstNotO hstNotP' hdisStIF hdisOP' hdisO_IF
      houtKeys hout' (by simp [stRow1, hst1]) (by simp [stRow1, hst2])
      hptFork hfSub hdisFO hs3R0 hs3R18' hs3R19
  have hdisO'I' : outWorkRows'.Disjoint inWork' := fun k ha hb => hdisO_IF' k ha (Finmap.mem_union.mpr (.inl hb))
  have hdisO'F : outWorkRows'.Disjoint restFrame := fun k ha hb => hdisO_IF' k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisOutRem : Disjoint outSet remSet :=
    Disjoint.mono_right (by rw [huEq]; exact Finset.subset_union_right) hdisOI_set
  have hdis1Rem : Disjoint p1Set remSet :=
    Disjoint.mono_right (by rw [huEq]; exact Finset.subset_union_right) hdis1I
  have hdisFRem : Disjoint fSet remSet :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right (hpgKeys ▸ hwlRem.sub_pg) hdisNewAr,
        Finset.disjoint_union_left.mpr ⟨hdis1Rem, hdis2⟩⟩
  have hrunApp' : appendWorkCell12.Runs s3 t 20 (s.size + 5) := hrunApp.mono le_rfl (by omega)
  have hrunAll : pairTwoBranch12.Runs s t 255 (s.size + 5) :=
    (Routine.seq_runs (pReg 17) hrun1
      (Routine.seq_runs (pReg 17) hrun2'
        (Routine.seq_runs (pReg 17) hrunFork' hrunApp'))).mono
      (by omega) (by omega)
  exact ⟨t, pg', outWorkRows', (nd :: bA :: aA :: hiA :: loA :: arenaList), stRow', outHead', nextW,
    w, nd, remTail, fSet, remSet, hrunAll, by omega, htHeap, hstNotO', hstNotP', hstNotI',
    hdisOP'', hdisO'I', hdisO'F, hdisP'I', hdisP'F, hdisIF', hpg'Keys, hndAr', hspAr',
    houtKeys', rows_keys_erase_cons hinKeys hfr2, hwlOut', hwlRem',
    Finset.disjoint_union_left.mpr ⟨hdisOutRem, hdisFRem⟩,
    by
      ext x
      have hx : x ∈ (outSet ∪ p1Set) ∪ (p2Set ∪ remSet) ↔ x ∈ arenaList.toFinset := by
        rw [← huEq, hcov]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons,
        fSet] at hx ⊢
      constructor
      · rintro ((ho | ((rfl | rfl | rfl | rfl | rfl) | h1 | h2)) | hr)
        · exact .inr (.inr (.inr (.inr (.inr (hx.mp (.inl (.inl ho)))))))
        · exact .inl rfl
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inr (.inr (hx.mp (.inl (.inr h1)))))))
        · exact .inr (.inr (.inr (.inr (.inr (hx.mp (.inr (.inl h2)))))))
        · exact .inr (.inr (.inr (.inr (.inr (hx.mp (.inr (.inr hr)))))))
      · rintro (rfl | rfl | rfl | rfl | rfl | ha)
        · exact .inl (.inr (.inl (.inl rfl)))
        · exact .inl (.inr (.inl (.inr (.inr (.inr (.inr rfl))))))
        · exact .inl (.inr (.inl (.inr (.inr (.inr (.inl rfl))))))
        · exact .inl (.inr (.inl (.inr (.inr (.inl rfl)))))
        · exact .inl (.inr (.inl (.inr (.inl rfl))))
        · rcases hx.mpr ha with (ho | h1) | (h2 | hr)
          · exact .inl (.inl ho)
          · exact .inl (.inr (.inr (.inl h1)))
          · exact .inl (.inr (.inr (.inr h2)))
          · exact .inr hr,
    hnil, hcons, by rw [hst'0]; simp [stRow1], hst'1, hst'2,
    by rw [htR15, hs3R15]; rfl, htR18, htR19⟩

private theorem rows_empty_of_keys_empty {m : Rows 12} (h : m.keys = ∅) : m = ∅ := by
  apply Finmap.ext_lookup; intro k
  exact Finmap.lookup_eq_none.mpr fun hm => by
    have := Finmap.mem_keys.mpr hm; rw [h] at this; exact Finset.notMem_empty k this

private theorem pairPassStep12_one_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows inWorkRows restFrame : Rows 12}
    {stAddr c1 : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {p1 : RecordKeys.Page α} {nd1 : ℕ} {p1Set : Finset ℕ} {inTail : Option ℕ} {inSet : Finset ℕ}
    {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))))
    (hstNotO : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotI : stAddr ∉ inWorkRows) (hstNotF : stAddr ∉ restFrame)
    (hdisOP : outWorkRows.Disjoint pg) (hdisOI : outWorkRows.Disjoint inWorkRows) (hdisOF : outWorkRows.Disjoint restFrame)
    (hdisPI : pg.Disjoint inWorkRows) (hdisIF : inWorkRows.Disjoint restFrame)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hinKeys : inWorkRows.keys = [c1].toFinset)
    (hin : WorkList12 childAddr tickets pg inWorkRows [(p1, nd1, p1Set)] (.ptr c1) inTail [c1] inSet)
    (hdisOI_set : Disjoint outSet inSet)
    (hcov : outSet ∪ inSet = arenaList.toFinset)
    (hst0 : stRow 0 = .ptr c1) (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (outWorkRows' : Rows 12) (w : ℕ) (stRow' : Fin 12 → Word) (outHead' : Word),
      pairPassStep12.Runs s t 45 s.size ∧
      t.size = s.size ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg ∪ ((∅ : Rows 12) ∪ restFrame))) ∧
      stAddr ∉ outWorkRows' ∧ outWorkRows'.Disjoint pg ∧ outWorkRows'.Disjoint restFrame ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      WorkList12 childAddr tickets pg outWorkRows' (outPs ++ [(p1, nd1, p1Set)]) outHead' (some w) (outCells ++ [w]) (outSet ∪ p1Set) ∧
      outSet ∪ p1Set = arenaList.toFinset ∧
      stRow' 0 = .nil ∧ stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧
      t.reg (pReg 14) = .scalar 1 ∧
      t.reg (pReg 15) = Arena.front arenaList .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  obtain ⟨s1, nextW, _, remSet, hrunPop, hs1Sz, hs1Heap, _, _, _, _,
      hinKeys1, hpt1, hsub1, _, hinEq, hwlRem, hnil, _, hs1R0, hs1R3, hs1R15, hs1R18, hs1R19⟩ :=
    pairPopFirst12_runs s hheap hstNotI hdisOI hdisPI hdisIF hinKeys hin hst0 rfl r18 r19
  have hnextNil : nextW = .nil := hnil rfl
  have hremEmpty : remSet = ∅ := by cases hwlRem; rfl
  have hinEmpty : inWorkRows.erase c1 = ∅ := rows_empty_of_keys_empty (by simpa using hinKeys1)
  have hs1Heap' : s1.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)) := by
    rw [hs1Heap, hinEmpty]; ext k; simp
  have hdisP1Out : Disjoint p1Set outSet := by
    rw [hinEq, hremEmpty, Finset.union_empty] at hdisOI_set; exact hdisOI_set.symm
  obtain ⟨s2, outWorkRows', w, stRow', outHead', hrunOne, hs2Sz0, hs2Heap, hstNotO', hdisOP', hdisOF',
      houtKeys', hwlOut', hst'0, hst'1, hst'2, hs2R15, hs2R18, hs2R19⟩ :=
    pairOneBranch12_runs s1 hs1Heap' hstNotO hstNotP hstNotF hdisOP hdisOF houtKeys hout
      hst1 hst2 hpt1 hsub1 hdisP1Out hs1R0 hs1R18 hs1R19
  have hs2Sz : s2.size = s.size := by omega
  have htest1 : (Comparison.equal (pReg 3) (pReg 19)).target s1 = some true := by
    simp [Comparison.target, hs1R3, hnextNil, hs1R19]
  have hrunBr1 : (Routine.branch (.equal (pReg 3) (pReg 19)) pairOneBranch12 pairTwoBranch12).Runs
      s1 s2 26 s.size :=
    (Routine.branch_runs (Q := pairTwoBranch12) htest1 hrunOne).mono (by omega) (by omega)
  have hlkSt2 : s2.heap.lookup stAddr = some stRow' := by
    rw [hs2Heap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let s3 : Store PageRegs 12 := s2.put (pReg 1) .nil
  have hev3 : (Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).exec s2 = some s3 := by
    simp [Script.exec, Atom.exec, hs2R18, hlkSt2, hst'0, s3]
  have hrun3 : ((Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).code (pReg 17)).Runs
      s2 s3 2 s.size :=
    ((Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).sound (pReg 17) hev3).1.mono
      (by simp [Script.cost]) (by rw [hs2Sz])
  let t : Store PageRegs 12 := s3.put (pReg 14) (.scalar 1)
  have htest2 : (Comparison.equal (pReg 1) (pReg 19)).target s3 = some true := by
    simp [Comparison.target, s3, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs2R19]
  have hev4 : (assign (.constant 1 (pReg 14)) : Script PageRegs 12).exec s3 = some t := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, t]
  have hs3Sz : s3.size = s.size := hs2Sz
  have hrun4 : (Routine.branch (.equal (pReg 1) (pReg 19))
      ((assign (.constant 1 (pReg 14))).code (pReg 17))
      ((assign (.clear (pReg 14))).code (pReg 17))).Runs s3 t 3 s.size :=
    (Routine.branch_runs (Q := (assign (.clear (pReg 14))).code (pReg 17)) htest2
      ((assign (.constant 1 (pReg 14))).sound (pReg 17) hev4).1).mono
      (by simp [Script.cost, assign]) (by rw [hs3Sz]; simp)
  have hrunAll : pairPassStep12.Runs s t 45 s.size :=
    (Routine.seq_runs (pReg 17) hrunPop
      (Routine.seq_runs (pReg 17) hrunBr1
        (Routine.seq_runs (pReg 17) hrun3 hrun4))).mono (by omega) (by omega)
  exact ⟨t, outWorkRows', w, stRow', outHead', hrunAll, hs3Sz,
    by change s2.heap = _; rw [hs2Heap]; ext k; simp,
    hstNotO', hdisOP', hdisOF', houtKeys', hwlOut',
    by rw [← hcov, hinEq, hremEmpty, Finset.union_empty],
    hst'0, hst'1, hst'2,
    by simp [t, Store.put],
    by simp [t, s3, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 14),
      pReg_ne (by decide : (15 : Fin 20) ≠ 1), hs2R15, hs1R15, r15],
    by simp [t, s3, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 14),
      pReg_ne (by decide : (18 : Fin 20) ≠ 1), hs2R18],
    by simp [t, s3, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
      pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs2R19]⟩

private theorem pairPassStep12_two_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg outWorkRows inWorkRows restFrame : Rows 12}
    {stAddr c1 c2 : ℕ} {stRow : Fin 12 → Word}
    {outPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {outHead : Word} {outTail : Option ℕ} {outCells : List ℕ} {outSet : Finset ℕ}
    {p1 p2 : RecordKeys.Page α} {nd1 nd2 : ℕ} {p1Set p2Set : Finset ℕ}
    {remPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {inTail : Option ℕ} {cRest : List ℕ} {inSet : Finset ℕ}
    {arenaList : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))))
    (hstNotO : stAddr ∉ outWorkRows) (hstNotP : stAddr ∉ pg) (hstNotI : stAddr ∉ inWorkRows) (hstNotF : stAddr ∉ restFrame)
    (hdisOP : outWorkRows.Disjoint pg) (hdisOI : outWorkRows.Disjoint inWorkRows) (hdisOF : outWorkRows.Disjoint restFrame)
    (hdisPI : pg.Disjoint inWorkRows) (hdisPF : pg.Disjoint restFrame) (hdisIF : inWorkRows.Disjoint restFrame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (houtKeys : outWorkRows.keys = outCells.toFinset)
    (hout : WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet)
    (hinKeys : inWorkRows.keys = (c1 :: c2 :: cRest).toFinset)
    (hin : WorkList12 childAddr tickets pg inWorkRows
      ((p1, nd1, p1Set) :: (p2, nd2, p2Set) :: remPs) (.ptr c1) inTail (c1 :: c2 :: cRest) inSet)
    (hdisOI_set : Disjoint outSet inSet)
    (hcov : outSet ∪ inSet = arenaList.toFinset)
    (hst0 : stRow 0 = .ptr c1) (hst1 : stRow 1 = outHead) (hst2 : stRow 2 = optTailWord outTail)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' outWorkRows' inWorkRows' : Rows 12) (arenaList' : List ℕ)
      (stRow' : Fin 12 → Word) (outHead' nextW : Word) (w nd : ℕ)
      (remTail : Option ℕ) (fSet remSet : Finset ℕ),
      pairPassStep12.Runs s t 275 (s.size + 4) ∧
      t.size = s.size + 4 ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ (inWorkRows' ∪ restFrame))) ∧
      stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧ stAddr ∉ inWorkRows' ∧
      outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint inWorkRows' ∧ outWorkRows'.Disjoint restFrame ∧
      pg'.Disjoint inWorkRows' ∧ pg'.Disjoint restFrame ∧ inWorkRows'.Disjoint restFrame ∧
      pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
      outWorkRows'.keys = (outCells ++ [w]).toFinset ∧
      inWorkRows'.keys = cRest.toFinset ∧
      WorkList12 childAddr tickets pg' outWorkRows'
        (outPs ++ [(RecordKeys.Page.link p1 p2, nd, fSet)]) outHead' (some w) (outCells ++ [w]) (outSet ∪ fSet) ∧
      WorkList12 childAddr tickets pg' inWorkRows' remPs nextW remTail cRest remSet ∧
      Disjoint (outSet ∪ fSet) remSet ∧
      (outSet ∪ fSet) ∪ remSet = arenaList'.toFinset ∧
      stRow' 0 = nextW ∧ stRow' 1 = outHead' ∧ stRow' 2 = .ptr w ∧
      t.reg (pReg 14) = workFlag remPs ∧
      t.reg (pReg 15) = Arena.front arenaList' .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  obtain ⟨s1, nextW1, remTail1, remSet1, hrunPop, hs1Sz, hs1Heap, hstNotI1, hdisOI1, hdisPI1, hdisIF1,
      hinKeys1, hpt1, hsub1, hdis1Rem1, hinEq, hwlRem1, _, _, hs1R0, hs1R3, hs1R15, hs1R18, hs1R19⟩ :=
    pairPopFirst12_runs s hheap hstNotI hdisOI hdisPI hdisIF hinKeys hin hst0 rfl r18 r19
  have hnext1Eq : nextW1 = .ptr c2 := by cases hwlRem1 <;> rfl
  rw [hnext1Eq] at hwlRem1 hs1R3
  have hdis1O : Disjoint p1Set outSet :=
    (Disjoint.mono_right (by rw [hinEq]; exact Finset.subset_union_left) hdisOI_set).symm
  have hdisO_rem1 : Disjoint outSet remSet1 :=
    Disjoint.mono_right (by rw [hinEq]; exact Finset.subset_union_right) hdisOI_set
  have hcov1 : (outSet ∪ p1Set) ∪ remSet1 = arenaList.toFinset := by
    rw [Finset.union_assoc, ← hinEq, hcov]
  obtain ⟨s2, pg', outWorkRows', arenaList', stRow', outHead', nextW2, w, nd, remTail2, fSet, remSet2,
      hrunTwo, hs2Sz0, hs2Heap, hstNotO', hstNotP', hstNotI', hdisOP', hdisOI', hdisOF',
      hdisPI', hdisPF', hdisIF', hpg'Keys, hndAr', hspAr', houtKeys', hinKeys',
      hwlOut', hwlRem', hdisOR2, hcov', hnil2, hcons2, hst'0, hst'1, hst'2,
      hs2R15, hs2R18, hs2R19⟩ :=
    pairTwoBranch12_runs s1 hs1Heap hstNotO hstNotP hstNotI1 hstNotF hdisOP hdisOI1 hdisOF
      hdisPI1 hdisPF hdisIF1 hpgKeys hndAr hspAr htkF houtKeys hout hinKeys1 hwlRem1
      hpt1 hsub1 hdis1O hdis1Rem1 hdisO_rem1 hcov1 hst1 hst2 hs1R0 hs1R3 (hs1R15.trans r15) hs1R18 hs1R19
  have hs2Sz : s2.size = s.size + 4 := by omega
  have htest1 : (Comparison.equal (pReg 3) (pReg 19)).target s1 = some false := by
    simp [Comparison.target, hs1R3, hs1R19]
  have hrunBr1 : (Routine.branch (.equal (pReg 3) (pReg 19)) pairOneBranch12 pairTwoBranch12).Runs
      s1 s2 256 (s.size + 4) :=
    (Routine.branch_runs (P := pairOneBranch12) htest1 hrunTwo).mono (by omega) (by omega)
  have hlkSt2 : s2.heap.lookup stAddr = some stRow' := by
    rw [hs2Heap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let s3 : Store PageRegs 12 := s2.put (pReg 1) nextW2
  have hev3 : (Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).exec s2 = some s3 := by
    simp [Script.exec, Atom.exec, hs2R18, hlkSt2, hst'0, s3]
  have hrun3 : ((Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).code (pReg 17)).Runs
      s2 s3 2 (s.size + 4) :=
    ((Script.atom (.read (pReg 18) 0 (pReg 1)) : Script PageRegs 12).sound (pReg 17) hev3).1.mono
      (by simp [Script.cost]) (by rw [hs2Sz])
  let t : Store PageRegs 12 := s3.put (pReg 14) (workFlag remPs)
  have hs3Sz : s3.size = s.size + 4 := hs2Sz
  have hs3R1 : s3.reg (pReg 1) = nextW2 := by simp [s3, Store.put]
  have hs3R19 : s3.reg (pReg 19) = .nil := by simp [s3, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs2R19]
  have hrun4 : (Routine.branch (.equal (pReg 1) (pReg 19))
      ((assign (.constant 1 (pReg 14))).code (pReg 17))
      ((assign (.clear (pReg 14))).code (pReg 17))).Runs s3 t 3 (s.size + 4) := by
    cases remPs with
    | nil =>
      have hn := hnil2 rfl
      have htest : (Comparison.equal (pReg 1) (pReg 19)).target s3 = some true := by
        simp [Comparison.target, hs3R1, hn, hs3R19]
      have hev4 : (assign (.constant 1 (pReg 14)) : Script PageRegs 12).exec s3 = some t := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, t, workFlag]
      exact (Routine.branch_runs (Q := (assign (.clear (pReg 14))).code (pReg 17)) htest
        ((assign (.constant 1 (pReg 14))).sound (pReg 17) hev4).1).mono
        (by simp [Script.cost, assign]) (by rw [hs3Sz]; simp)
    | cons _ _ =>
      obtain ⟨c3, hc3⟩ := hcons2 (by simp)
      have htest : (Comparison.equal (pReg 1) (pReg 19)).target s3 = some false := by
        simp [Comparison.target, hs3R1, hc3, hs3R19]
      have hev4 : (assign (.clear (pReg 14)) : Script PageRegs 12).exec s3 = some t := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, t, workFlag]
      exact (Routine.branch_runs (P := (assign (.constant 1 (pReg 14))).code (pReg 17)) htest
        ((assign (.clear (pReg 14))).sound (pReg 17) hev4).1).mono
        (by simp [Script.cost, assign]) (by rw [hs3Sz]; simp)
  have hrunAll : pairPassStep12.Runs s t 275 (s.size + 4) :=
    (Routine.seq_runs (pReg 17) hrunPop
      (Routine.seq_runs (pReg 17) hrunBr1
        (Routine.seq_runs (pReg 17) hrun3 hrun4))).mono (by omega) (by omega)
  exact ⟨t, pg', outWorkRows', (inWorkRows.erase c1).erase c2, arenaList', stRow', outHead', nextW2,
    w, nd, remTail2, fSet, remSet2, hrunAll, hs3Sz, hs2Heap, hstNotO', hstNotP', hstNotI',
    hdisOP', hdisOI', hdisOF', hdisPI', hdisPF', hdisIF', hpg'Keys, hndAr', hspAr',
    houtKeys', hinKeys', hwlOut', hwlRem', hdisOR2, hcov', hst'0, hst'1, hst'2,
    by simp [t, Store.put],
    by simp [t, s3, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 14),
      pReg_ne (by decide : (15 : Fin 20) ≠ 1), hs2R15],
    by simp [t, s3, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 14),
      pReg_ne (by decide : (18 : Fin 20) ≠ 1), hs2R18],
    by simp [t, s3, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
      pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs2R19]⟩

private theorem pairPassLoop12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets restFrame : Rows 12} {stAddr : ℕ}
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (n : ℕ) :
    ∀ {pg outWorkRows inWorkRows : Rows 12} {stRow : Fin 12 → Word}
      {outPs inPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
      {outHead inHead : Word} {outTail inTail : Option ℕ}
      {outCells inCells arenaList : List ℕ} {outSet inSet : Finset ℕ}
      (s : Store PageRegs 12),
      inPs.length = n →
      s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ (inWorkRows ∪ restFrame))) →
      stAddr ∉ outWorkRows → stAddr ∉ pg → stAddr ∉ inWorkRows → stAddr ∉ restFrame →
      outWorkRows.Disjoint pg → outWorkRows.Disjoint inWorkRows → outWorkRows.Disjoint restFrame →
      pg.Disjoint inWorkRows → pg.Disjoint restFrame → inWorkRows.Disjoint restFrame →
      pg.keys = arenaList.toFinset → arenaList.Nodup →
      Arena.SpineAt (F := 10) 10 pg arenaList →
      outWorkRows.keys = outCells.toFinset →
      WorkList12 childAddr tickets pg outWorkRows outPs outHead outTail outCells outSet →
      inWorkRows.keys = inCells.toFinset →
      WorkList12 childAddr tickets pg inWorkRows inPs inHead inTail inCells inSet →
      Disjoint outSet inSet →
      outSet ∪ inSet = arenaList.toFinset →
      stRow 0 = inHead → stRow 1 = outHead → stRow 2 = optTailWord outTail →
      s.reg (pReg 14) = workFlag inPs →
      s.reg (pReg 15) = Arena.front arenaList .nil →
      s.reg (pReg 18) = .ptr stAddr →
      s.reg (pReg 19) = .nil →
      ∃ (t : Store PageRegs 12) (pg' outWorkRows' : Rows 12) (arenaList' outCells' : List ℕ)
        (stRow' : Fin 12 → Word) (outPs' : List (RecordKeys.Page α × ℕ × Finset ℕ))
        (outHead' : Word) (outTail' : Option ℕ) (outSet' : Finset ℕ),
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) pairPassStep12).Runs s t
          (280 * (n / 2) + 50) (s.size + 4 * (n / 2)) ∧
        t.size = s.size + 4 * (n / 2) ∧
        t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ restFrame)) ∧
        stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧
        outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint restFrame ∧ pg'.Disjoint restFrame ∧
        pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
        Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
        outWorkRows'.keys = outCells'.toFinset ∧
        WorkList12 childAddr tickets pg' outWorkRows' outPs' outHead' outTail' outCells' outSet' ∧
        outSet' = arenaList'.toFinset ∧
        outPs'.map Prod.fst = outPs.map Prod.fst ++ (RecordKeys.Page.pairs (inPs.map Prod.fst)).ret ∧
        stRow' 1 = outHead' ∧
        t.reg (pReg 15) = Arena.front arenaList' .nil ∧
        t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pg outWorkRows inWorkRows stRow outPs inPs outHead inHead outTail inTail
      outCells inCells arenaList outSet inSet s hn hheap hstNotO hstNotP hstNotI hstNotF
      hdisOP hdisOI hdisOF hdisPI hdisPF hdisIF hpgKeys hndAr hspAr houtKeys hout hinKeys hin
      hdisOI_set hcov hst0 hst1 hst2 r14 r15 r18 r19
    match inPs with
    | [] =>
      subst hn
      have hinCs : inCells = [] := List.eq_nil_of_length_eq_zero hin.length_eq
      have hinSetE : inSet = ∅ := by cases hin; rfl
      have hinEmpty : inWorkRows = ∅ := rows_empty_of_keys_empty (by simpa [hinCs] using hinKeys)
      have hdone : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
        simp [Comparison.target, r14, r19, workFlag]
      have hheap' : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (outWorkRows ∪ (pg ∪ restFrame)) := by
        rw [hheap, hinEmpty]; ext k; simp
      exact ⟨s, pg, outWorkRows, arenaList, outCells, stRow, outPs, outHead, outTail, outSet,
        (Routine.while_done (reg := pReg 17) (body := pairPassStep12) hdone).mono (by simp) (by simp),
        by simp, hheap', hstNotO, hstNotP, hdisOP, hdisOF, hdisPF, hpgKeys, hndAr, hspAr,
        houtKeys, hout, by simpa [hinSetE] using hcov,
        by simp [RecordKeys.Page.pairs], hst1, r15, r18, r19⟩
    | [(p1, nd1, p1Set)] =>
      subst hn
      have hlen1 := hin.length_eq
      rcases inCells with _ | ⟨c1, _ | _⟩
      · simp at hlen1
      · have hinHeadEq : inHead = .ptr c1 := by cases hin <;> rfl
        rw [hinHeadEq] at hin hst0
        have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
          simp [Comparison.target, r14, r19, workFlag]
        obtain ⟨t, outWorkRows', w, stRow', outHead', hstep, htSz, htHeap, hstNotO', hdisOP', hdisOF',
            houtKeys', hwlOut', hcov', _, hst'1, _, htR14, htR15, htR18, htR19⟩ :=
          pairPassStep12_one_runs s hheap hstNotO hstNotP hstNotI hstNotF hdisOP hdisOI hdisOF
            hdisPI hdisIF houtKeys hout hinKeys hin hdisOI_set hcov hst0 hst1 hst2 r15 r18 r19
        have hdone : (Comparison.equal (pReg 14) (pReg 19)).target t = some false := by
          simp [Comparison.target, htR14, htR19]
        have hcomb : (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) pairPassStep12).Runs s t
            (280 * ([(p1, nd1, p1Set)].length / 2) + 50) (s.size + 4 * ([(p1, nd1, p1Set)].length / 2)) :=
          (Routine.while_step hgo hstep (Routine.while_done (reg := pReg 17) (body := pairPassStep12) hdone)).mono
            (by simp) (by simp [htSz])
        exact ⟨t, pg, outWorkRows', arenaList, outCells ++ [w], stRow', outPs ++ [(p1, nd1, p1Set)],
          outHead', some w, outSet ∪ p1Set, hcomb, by simpa using htSz,
          by rw [htHeap]; ext k; simp, hstNotO', hstNotP, hdisOP', hdisOF', hdisPF,
          hpgKeys, hndAr, hspAr, houtKeys', hwlOut', hcov',
          by simp [RecordKeys.Page.pairs], hst'1, htR15, htR18, htR19⟩
      · simp at hlen1
    | (p1, nd1, p1Set) :: (p2, nd2, p2Set) :: remPs =>
      have hlen2 := hin.length_eq
      rcases inCells with _ | ⟨c1, _ | ⟨c2, cRest⟩⟩
      · simp at hlen2
      · simp at hlen2
      · have hinHeadEq : inHead = .ptr c1 := by cases hin; rfl
        rw [hinHeadEq] at hin hst0
        have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
          simp [Comparison.target, r14, r19, workFlag]
        obtain ⟨u, pg1, outWork1, inWork1, arena1, stRow1, outHead1, nextW1, w1, nd1', remTail1, fSet1, remSet1,
            hstep, huSz, hheap1, hstNotO1, hstNotP1, hstNotI1, hdisOP1, hdisOI1, hdisOF1,
            hdisPI1, hdisPF1, hdisIF1, hpgKeys1, hndAr1, hspAr1, houtKeys1, hinKeys1,
            hwlOut1, hwlRem1, hdisOR1, hcov1, hst1_0, hst1_1, hst1_2,
            huR14, huR15, huR18, huR19⟩ :=
          pairPassStep12_two_runs s hheap hstNotO hstNotP hstNotI hstNotF hdisOP hdisOI hdisOF
            hdisPI hdisPF hdisIF hpgKeys hndAr hspAr htkF houtKeys hout hinKeys hin
            hdisOI_set hcov hst0 hst1 hst2 r15 r18 r19
        have hlt : remPs.length < n := by simp only [List.length_cons] at hn; omega
        obtain ⟨t, pg', outWork', arena', outCells', stRow', outPs', outHead', outTail', outSet',
            hrest, htSz, hheap', hstNotO', hstNotP', hdisOP', hdisOF', hdisPF',
            hpgKeys', hndAr', hspAr', houtKeys', hwlOut', hcov', hmap', hst1',
            htR15, htR18, htR19⟩ :=
          ih remPs.length hlt u rfl hheap1 hstNotO1 hstNotP1 hstNotI1 hstNotF
            hdisOP1 hdisOI1 hdisOF1 hdisPI1 hdisPF1 hdisIF1 hpgKeys1 hndAr1 hspAr1
            houtKeys1 hwlOut1 hinKeys1 hwlRem1 hdisOR1 hcov1 hst1_0 hst1_1
            (by simpa [optTailWord] using hst1_2) huR14 huR15 huR18 huR19
        have hdiv : n / 2 = remPs.length / 2 + 1 := by simp only [List.length_cons] at hn; omega
        have hcomb : (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) pairPassStep12).Runs s t
            (280 * (n / 2) + 50) (s.size + 4 * (n / 2)) :=
          (Routine.while_step hgo hstep hrest).mono (by omega) (by rw [huSz]; omega)
        refine ⟨t, pg', outWork', arena', outCells', stRow', outPs', outHead', outTail', outSet',
          hcomb, by omega, hheap', hstNotO', hstNotP', hdisOP', hdisOF', hdisPF',
          hpgKeys', hndAr', hspAr', houtKeys', hwlOut', hcov', ?_, hst1', htR15, htR18, htR19⟩
        rw [hmap']
        simp [RecordKeys.Page.pairs, List.append_assoc]

private theorem pairs_ret_length {α : Type*} (xs : List (RecordKeys.Page α)) :
    (RecordKeys.Page.pairs xs).ret.length = xs.length - xs.length / 2 := by
  induction xs using RecordKeys.Page.pairs.induct with
  | case1 => simp [RecordKeys.Page.pairs]
  | case2 a => simp [RecordKeys.Page.pairs]
  | case3 a b xs ih =>
    simp only [RecordKeys.Page.pairs, List.length_cons] at ih ⊢
    omega

private theorem pairPass12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg inWorkRows restFrame : Rows 12} {stAddr : ℕ} {stRow : Fin 12 → Word}
    {inPs : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {inHead : Word} {inTail : Option ℕ} {inCells arenaList : List ℕ} {inSet : Finset ℕ}
    (s : Store PageRegs 12)
    (hge2 : 2 ≤ inPs.length)
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (inWorkRows ∪ (pg ∪ restFrame)))
    (hstNotI : stAddr ∉ inWorkRows) (hstNotP : stAddr ∉ pg) (hstNotF : stAddr ∉ restFrame)
    (hdisIP : inWorkRows.Disjoint pg) (hdisIF : inWorkRows.Disjoint restFrame) (hdisPF : pg.Disjoint restFrame)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (hinKeys : inWorkRows.keys = inCells.toFinset)
    (hin : WorkList12 childAddr tickets pg inWorkRows inPs inHead inTail inCells inSet)
    (hcov : inSet = arenaList.toFinset)
    (hst0 : stRow 0 = inHead)
    (r15 : s.reg (pReg 15) = Arena.front arenaList .nil)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg' outWorkRows' : Rows 12) (arenaList' outCells' : List ℕ)
      (stRow' : Fin 12 → Word) (outPs' : List (RecordKeys.Page α × ℕ × Finset ℕ))
      (outHead' : Word) (outTail' : Option ℕ) (outSet' : Finset ℕ),
      pairPass12.Runs s t (350 * (inPs.length / 2)) (s.size + 4 * (inPs.length / 2)) ∧
      t.size = s.size + 4 * (inPs.length / 2) ∧
      t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ restFrame)) ∧
      stAddr ∉ outWorkRows' ∧ stAddr ∉ pg' ∧
      outWorkRows'.Disjoint pg' ∧ outWorkRows'.Disjoint restFrame ∧ pg'.Disjoint restFrame ∧
      pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
      outWorkRows'.keys = outCells'.toFinset ∧
      WorkList12 childAddr tickets pg' outWorkRows' outPs' outHead' outTail' outCells' outSet' ∧
      outSet' = arenaList'.toFinset ∧
      outPs'.map Prod.fst = (RecordKeys.Page.pairs (inPs.map Prod.fst)).ret ∧
      outPs'.length = inPs.length - inPs.length / 2 ∧
      stRow' 0 = outHead' ∧
      t.reg (pReg 15) = Arena.front arenaList' .nil ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  have hflagIn : workFlag inPs = .nil := by cases inPs with | nil => simp at hge2 | cons => rfl
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let stRow1 := Function.update (Function.update stRow 1 .nil) 2 .nil
  let s1 : Store PageRegs 12 := ⟨Function.update s.reg (pReg 14) .nil, s.heap.insert stAddr stRow1⟩
  have hev1 : (ops [.write (pReg 18) 1 (pReg 19), .write (pReg 18) 2 (pReg 19),
      .assignment (.clear (pReg 14))] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r18, r19, hlkSt,
      Finmap.insert_insert, s1, stRow1]
  have hrun1 : ((ops [.write (pReg 18) 1 (pReg 19), .write (pReg 18) 2 (pReg 19),
      .assignment (.clear (pReg 14))] : Script PageRegs 12).code (pReg 17)).Runs s s1 6 s.size :=
    ((ops [.write (pReg 18) 1 (pReg 19), .write (pReg 18) 2 (pReg 19),
      .assignment (.clear (pReg 14))] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hstInS : stAddr ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt)
  have hs1Sz : s1.size = s.size := by
    change (s.heap.insert stAddr stRow1).keys.card = s.heap.keys.card
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstInS]
  have hs1Heap : s1.heap = ((∅ : Rows 12).insert stAddr stRow1) ∪ ((∅ : Rows 12) ∪ (pg ∪ (inWorkRows ∪ restFrame))) := by
    change s.heap.insert stAddr stRow1 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot1 : k ∉ (∅ : Rows 12).insert stAddr stRow1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot0 : k ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot1, Finmap.lookup_union_right hnot0,
        Finmap.lookup_union_right Finmap.notMem_empty]
      by_cases hi : k ∈ inWorkRows
      · have hnp : k ∉ pg := fun m => hdisIP k hi m
        rw [Finmap.lookup_union_left hi, Finmap.lookup_union_right hnp, Finmap.lookup_union_left hi]
      · rw [Finmap.lookup_union_right hi]
        by_cases hp : k ∈ pg
        · rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
        · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hp, Finmap.lookup_union_right hi]
  obtain ⟨s2, pg', outWorkRows', arenaList', outCells', stRow2, outPs', outHead', outTail', outSet',
      hrunLoop, hs2Sz0, hs2Heap, hstNotO', hstNotP', hdisOP', hdisOF', hdisPF',
      hpg'Keys, hndAr', hspAr', houtKeys', hwlOut', hcov', hmap', hst2_1,
      hs2R15, hs2R18, hs2R19⟩ :=
    pairPassLoop12_runs htkF inPs.length s1 rfl hs1Heap
      Finmap.notMem_empty hstNotP hstNotI hstNotF
      (fun _ h => (Finmap.notMem_empty h).elim)
      (fun _ h => (Finmap.notMem_empty h).elim)
      (fun _ h => (Finmap.notMem_empty h).elim)
      hdisIP.symm hdisPF hdisIF hpgKeys hndAr hspAr (by simp) .nil hinKeys hin
      (Finset.disjoint_empty_left _) (by simpa using hcov)
      (by simp [stRow1, hst0]) (by simp [stRow1]) (by simp [stRow1, optTailWord])
      (by simp [s1, hflagIn])
      (by simp [s1, pReg_ne (by decide : (15 : Fin 20) ≠ 14), r15])
      (by simp [s1, pReg_ne (by decide : (18 : Fin 20) ≠ 14), r18])
      (by simp [s1, pReg_ne (by decide : (19 : Fin 20) ≠ 14), r19])
  have hs2Sz : s2.size = s.size + 4 * (inPs.length / 2) := by rw [hs2Sz0, hs1Sz]
  have hlkSt2 : s2.heap.lookup stAddr = some stRow2 := by
    rw [hs2Heap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  let stRow' := Function.update stRow2 0 outHead'
  let t : Store PageRegs 12 := ⟨Function.update s2.reg (pReg 0) outHead', s2.heap.insert stAddr stRow'⟩
  have hev3 : (ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).exec s2 = some t := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs2R18, hlkSt2, hst2_1, t, stRow',
      pReg_ne (by decide : (18 : Fin 20) ≠ 0)]
  have hrun3 : ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).code (pReg 17)).Runs
      s2 t 4 (s.size + 4 * (inPs.length / 2)) :=
    ((ops [.read (pReg 18) 1 (pReg 0), .write (pReg 18) 0 (pReg 0)] : Script PageRegs 12).sound (pReg 17) hev3).1.mono
      (by simp [Script.cost, ops]) (by rw [hs2Sz])
  have hstIn2 : stAddr ∈ s2.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkSt2)
  have htSz : t.size = s.size + 4 * (inPs.length / 2) := by
    change (s2.heap.insert stAddr stRow').keys.card = s.size + 4 * (inPs.length / 2)
    rw [rows_keys_insert_eq, Finset.insert_eq_of_mem hstIn2]; exact hs2Sz
  have htHeap : t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (outWorkRows' ∪ (pg' ∪ restFrame)) := by
    change s2.heap.insert stAddr stRow' = _
    rw [hs2Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot' : k ∉ (∅ : Rows 12).insert stAddr stRow' := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hnot2 : k ∉ (∅ : Rows 12).insert stAddr stRow2 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot', Finmap.lookup_union_right hnot2]
  have hqGe1 : 1 ≤ inPs.length / 2 := by omega
  have hrunAll : pairPass12.Runs s t (350 * (inPs.length / 2)) (s.size + 4 * (inPs.length / 2)) :=
    (Routine.seq_runs (pReg 17) hrun1 (Routine.seq_runs (pReg 17) hrunLoop hrun3)).mono
      (by omega) (by rw [hs1Sz]; omega)
  have hmapEq : outPs'.map Prod.fst = (RecordKeys.Page.pairs (inPs.map Prod.fst)).ret := by simpa using hmap'
  have hlenOut : outPs'.length = inPs.length - inPs.length / 2 := by
    have h1 := congrArg List.length hmapEq
    rw [List.length_map, pairs_ret_length, List.length_map] at h1
    exact h1
  exact ⟨t, pg', outWorkRows', arenaList', outCells', stRow', outPs', outHead', outTail', outSet',
    hrunAll, htSz, htHeap, hstNotO', hstNotP', hdisOP', hdisOF', hdisPF',
    hpg'Keys, hndAr', hspAr', houtKeys', hwlOut', hcov', hmapEq, hlenOut,
    by simp [stRow'],
    by simp [t, pReg_ne (by decide : (15 : Fin 20) ≠ 0), hs2R15],
    by simp [t, pReg_ne (by decide : (18 : Fin 20) ≠ 0), hs2R18],
    by simp [t, pReg_ne (by decide : (19 : Fin 20) ≠ 0), hs2R19]⟩

private def collapseFlag {α : Type*} : List α → Word
  | [_] => .scalar 1
  | _ => .nil

private theorem collapseCheck12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg workRows restFrame : Rows 12} {stAddr : ℕ} {stRow : Fin 12 → Word}
    {ps : List (RecordKeys.Page α × ℕ × Finset ℕ)}
    {workHead : Word} {workTail : Option ℕ} {workCells : List ℕ} {workSet : Finset ℕ}
    (s : Store PageRegs 12)
    (hne : ps ≠ [])
    (hheap : s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (workRows ∪ (pg ∪ restFrame)))
    (hstNotW : stAddr ∉ workRows)
    (hwl : WorkList12 childAddr tickets pg workRows ps workHead workTail workCells workSet)
    (hst0 : stRow 0 = workHead)
    (r18 : s.reg (pReg 18) = .ptr stAddr)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ t : Store PageRegs 12,
      collapseCheck12.Runs s t 10 s.size ∧
      t.heap = s.heap ∧ t.size = s.size ∧
      t.reg (pReg 14) = collapseFlag ps ∧
      t.reg (pReg 15) = s.reg (pReg 15) ∧
      t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  have hlkSt : s.heap.lookup stAddr = some stRow := by
    rw [hheap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  cases hwl with
  | nil => exact (hne rfl).elim
  | @single p0 nd0 s0 c row hlk _ h1 _ _ =>
    have hcNeSt : c ≠ stAddr := fun eq => hstNotW (eq ▸ Finmap.mem_of_lookup_eq_some hlk)
    have hlkC : s.heap.lookup c = some row := by
      have hnotSt : c ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hcNeSt Finmap.notMem_empty
      rw [hheap, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlk), hlk]
    let s1 := (s.put (pReg 1) (.ptr c)).put (pReg 2) .nil
    have hev1 : (ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Store.put, r18, hlkSt, hst0, hlkC, h1, s1]
    have hrun1 : ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).code (pReg 17)).Runs s s1 4 s.size :=
      ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
        (by simp [Script.cost, ops]) le_rfl
    let t := s1.put (pReg 14) (.scalar 1)
    have htest : (Comparison.equal (pReg 2) (pReg 19)).target s1 = some true := by
      simp [Comparison.target, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 2),
        pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19]
    have hev2 : (assign (.constant 1 (pReg 14)) : Script PageRegs 12).exec s1 = some t := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, t]
    have hrun2 : (Routine.branch (.equal (pReg 2) (pReg 19))
        ((assign (.constant 1 (pReg 14))).code (pReg 17))
        ((assign (.clear (pReg 14))).code (pReg 17))).Runs s1 t 3 s.size :=
      (Routine.branch_runs (Q := (assign (.clear (pReg 14))).code (pReg 17)) htest
        ((assign (.constant 1 (pReg 14))).sound (pReg 17) hev2).1).mono
        (by simp [Script.cost, assign]) (by change max s.size s.size ≤ s.size; simp)
    exact ⟨t, (Routine.seq_runs (pReg 17) hrun1 hrun2).mono (by omega) (by simp), rfl, rfl,
      by simp [t, Store.put, collapseFlag],
      by simp [t, s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 14),
        pReg_ne (by decide : (15 : Fin 20) ≠ 2), pReg_ne (by decide : (15 : Fin 20) ≠ 1)],
      by simp [t, s1, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 14),
        pReg_ne (by decide : (18 : Fin 20) ≠ 2), pReg_ne (by decide : (18 : Fin 20) ≠ 1), r18],
      by simp [t, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
        pReg_ne (by decide : (19 : Fin 20) ≠ 2), pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19]⟩
  | @cons p0 nd0 s0 ps' c next tail cRest uSet row hlk _ h1 _ _ _ _ htail =>
    have hpsNe : ps' ≠ [] := by cases htail <;> simp
    have hcNeSt : c ≠ stAddr := fun eq => hstNotW (eq ▸ Finmap.mem_of_lookup_eq_some hlk)
    have hlkC : s.heap.lookup c = some row := by
      have hnotSt : c ∉ (∅ : Rows 12).insert stAddr stRow := fun m => (Finmap.mem_insert.mp m).elim hcNeSt Finmap.notMem_empty
      rw [hheap, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlk), hlk]
    let s1 := (s.put (pReg 1) (.ptr c)).put (pReg 2) (.ptr next)
    have hev1 : (ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Store.put, r18, hlkSt, hst0, hlkC, h1, s1]
    have hrun1 : ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).code (pReg 17)).Runs s s1 4 s.size :=
      ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 1 (pReg 2)] : Script PageRegs 12).sound (pReg 17) hev1).1.mono
        (by simp [Script.cost, ops]) le_rfl
    let t := s1.put (pReg 14) .nil
    have htest : (Comparison.equal (pReg 2) (pReg 19)).target s1 = some false := by
      simp [Comparison.target, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 2),
        pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19]
    have hev2 : (assign (.clear (pReg 14)) : Script PageRegs 12).exec s1 = some t := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, t]
    have hrun2 : (Routine.branch (.equal (pReg 2) (pReg 19))
        ((assign (.constant 1 (pReg 14))).code (pReg 17))
        ((assign (.clear (pReg 14))).code (pReg 17))).Runs s1 t 3 s.size :=
      (Routine.branch_runs (P := (assign (.constant 1 (pReg 14))).code (pReg 17)) htest
        ((assign (.clear (pReg 14))).sound (pReg 17) hev2).1).mono
        (by simp [Script.cost, assign]) (by change max s.size s.size ≤ s.size; simp)
    have hfl : collapseFlag ((p0, nd0, s0) :: ps') = .nil := by cases ps' with | nil => exact (hpsNe rfl).elim | cons => rfl
    exact ⟨t, (Routine.seq_runs (pReg 17) hrun1 hrun2).mono (by omega) (by simp), rfl, rfl,
      by simp [t, Store.put, hfl],
      by simp [t, s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 14),
        pReg_ne (by decide : (15 : Fin 20) ≠ 2), pReg_ne (by decide : (15 : Fin 20) ≠ 1)],
      by simp [t, s1, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 14),
        pReg_ne (by decide : (18 : Fin 20) ≠ 2), pReg_ne (by decide : (18 : Fin 20) ≠ 1), r18],
      by simp [t, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 14),
        pReg_ne (by decide : (19 : Fin 20) ≠ 2), pReg_ne (by decide : (19 : Fin 20) ≠ 1), r19]⟩

private theorem collapseLoop12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets restFrame : Rows 12} {stAddr : ℕ}
    (fallback : RecordKeys.Page α)
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (n : ℕ) :
    ∀ {pg workRows : Rows 12} {stRow : Fin 12 → Word}
      {ps : List (RecordKeys.Page α × ℕ × Finset ℕ)}
      {workHead : Word} {workTail : Option ℕ} {workCells arenaList : List ℕ} {workSet : Finset ℕ}
      (s : Store PageRegs 12),
      ps.length = n → 1 ≤ n →
      s.heap = ((∅ : Rows 12).insert stAddr stRow) ∪ (workRows ∪ (pg ∪ restFrame)) →
      stAddr ∉ workRows → stAddr ∉ pg → stAddr ∉ restFrame →
      workRows.Disjoint pg → workRows.Disjoint restFrame → pg.Disjoint restFrame →
      pg.keys = arenaList.toFinset → arenaList.Nodup →
      Arena.SpineAt (F := 10) 10 pg arenaList →
      workRows.keys = workCells.toFinset →
      WorkList12 childAddr tickets pg workRows ps workHead workTail workCells workSet →
      workSet = arenaList.toFinset →
      stRow 0 = workHead →
      s.reg (pReg 14) = collapseFlag ps →
      s.reg (pReg 15) = Arena.front arenaList .nil →
      s.reg (pReg 18) = .ptr stAddr →
      s.reg (pReg 19) = .nil →
      ∃ (t : Store PageRegs 12) (pg' workRows' : Rows 12) (arenaList' : List ℕ)
        (stRow' : Fin 12 → Word) (cFinal rootNd : ℕ),
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17)
          (.seq (pReg 17) pairPass12 collapseCheck12)).Runs s t
          (420 * (n - 1) + 1) (s.size + 4 * (n - 1)) ∧
        t.size = s.size + 4 * (n - 1) ∧
        t.heap = ((∅ : Rows 12).insert stAddr stRow') ∪ (workRows' ∪ (pg' ∪ restFrame)) ∧
        stAddr ∉ workRows' ∧ stAddr ∉ pg' ∧
        workRows'.Disjoint pg' ∧ workRows'.Disjoint restFrame ∧ pg'.Disjoint restFrame ∧
        pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
        Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
        workRows'.keys = [cFinal].toFinset ∧
        WorkList12 childAddr tickets pg' workRows'
          [((RecordKeys.Page.collapse fallback (ps.map Prod.fst)).ret, rootNd, arenaList'.toFinset)]
          (.ptr cFinal) (some cFinal) [cFinal] arenaList'.toFinset ∧
        stRow' 0 = .ptr cFinal ∧
        t.reg (pReg 15) = Arena.front arenaList' .nil ∧
        t.reg (pReg 18) = .ptr stAddr ∧ t.reg (pReg 19) = .nil := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pg workRows stRow ps workHead workTail workCells arenaList workSet s hn hge1
      hheap hstNotW hstNotP hstNotF hdisWP hdisWF hdisPF hpgKeys hndAr hspAr hwkKeys hwl hcov
      hst0 r14 r15 r18 r19
    match ps with
    | [] => simp at hn; omega
    | [(p0, nd0, s0)] =>
      have hn1 : n = 1 := by simpa using hn.symm
      subst hn1
      have hlen1 := hwl.length_eq
      rcases workCells with _ | ⟨c0, _ | _⟩
      · simp at hlen1
      · cases hwl with
        | single row lk h0 h1 hpt hsub =>
          have hdone : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
            simp [Comparison.target, r14, r19, collapseFlag]
          have hcol : (RecordKeys.Page.collapse fallback [p0]).ret = p0 := by
            simp [RecordKeys.Page.collapse]
          refine ⟨s, pg, workRows, arenaList, stRow, c0, nd0,
            (Routine.while_done (reg := pReg 17)
              (body := .seq (pReg 17) pairPass12 collapseCheck12) hdone).mono (by simp) (by simp),
            by simp, hheap, hstNotW, hstNotP, hdisWP, hdisWF, hdisPF, hpgKeys, hndAr, hspAr,
            hwkKeys, ?_, hst0, r15, r18, r19⟩
          rw [hcov] at hpt hsub
          simpa [hcol] using WorkList12.single row lk h0 h1 hpt hsub
        | cons _ _ _ _ _ _ _ _ htail => cases htail
      · simp at hlen1
    | a :: b :: rest =>
      have hge2 : 2 ≤ (a :: b :: rest).length := by simp
      have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
        simp [Comparison.target, r14, r19, collapseFlag]
      obtain ⟨s1, pg1, work1, arena1, workCells1, stRow1, ps1, workHead1, workTail1, workSet1,
          hrunPass, hs1Sz, hheap1, hstNotW1, hstNotP1, hdisWP1, hdisWF1, hdisPF1,
          hpgKeys1, hndAr1, hspAr1, hwkKeys1, hwl1, hcov1, hmap1, hlen1, hst1_0,
          hs1R15, hs1R18, hs1R19⟩ :=
        pairPass12_runs s hge2 hheap hstNotW hstNotP hstNotF hdisWP hdisWF hdisPF
          hpgKeys hndAr hspAr htkF hwkKeys hwl hcov hst0 r15 r18 r19
      have hps1Ne : ps1 ≠ [] := by intro he; rw [he] at hlen1; simp at hlen1; omega
      obtain ⟨s2, hrunChk, hs2Heap, hs2Sz, hs2R14, hs2R15, hs2R18, hs2R19⟩ :=
        collapseCheck12_runs s1 hps1Ne hheap1 hstNotW1 hwl1 hst1_0 hs1R18 hs1R19
      have hstep : (Routine.seq (pReg 17) pairPass12 collapseCheck12).Runs s s2
          (350 * (n / 2) + 12) (s.size + 4 * (n / 2)) :=
        (Routine.seq_runs (pReg 17) hrunPass hrunChk).mono (by rw [hn]; omega) (by rw [hs1Sz, hn]; omega)
      have hlt : ps1.length < n := by rw [hlen1, hn]; omega
      have hge1' : 1 ≤ ps1.length := by rw [hlen1]; omega
      obtain ⟨t, pg', work', arena', stRow', cFinal, rootNd,
          hrest, htSz, hheap', hstNotW', hstNotP', hdisWP', hdisWF', hdisPF',
          hpgKeys', hndAr', hspAr', hwkKeys', hwl', hst'0, htR15, htR18, htR19⟩ :=
        ih ps1.length hlt s2 rfl hge1' (hs2Heap.trans hheap1) hstNotW1 hstNotP1 hstNotF
          hdisWP1 hdisWF1 hdisPF1 hpgKeys1 hndAr1 hspAr1 hwkKeys1 hwl1 hcov1 hst1_0
          hs2R14 (hs2R15.trans hs1R15) hs2R18 hs2R19
      have hcolEq : (RecordKeys.Page.collapse fallback ((a :: b :: rest).map Prod.fst)).ret =
          (RecordKeys.Page.collapse fallback (ps1.map Prod.fst)).ret := by
        rw [hmap1]; simp [RecordKeys.Page.collapse]
      have hcomb : (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17)
          (.seq (pReg 17) pairPass12 collapseCheck12)).Runs s t
          (420 * (n - 1) + 1) (s.size + 4 * (n - 1)) :=
        (Routine.while_step hgo hstep hrest).mono
          (by rw [hlen1, hn]; omega) (by rw [hs2Sz, hs1Sz, hlen1, hn]; omega)
      refine ⟨t, pg', work', arena', stRow', cFinal, rootNd,
        hcomb, by rw [htSz, hs2Sz, hs1Sz, hlen1, hn]; omega,
        hheap', hstNotW', hstNotP', hdisWP', hdisWF', hdisPF',
        hpgKeys', hndAr', hspAr', hwkKeys', ?_, hst'0, htR15, htR18, htR19⟩
      rw [hcolEq]; exact hwl'

private theorem WorkList12.of_singleton {α} {childAddr : α → ℕ} {tickets pg workRows : Rows 12}
    {p nd pSet c uSet}
    (hw : WorkList12 childAddr tickets pg workRows [(p, nd, pSet)] (.ptr c) (some c) [c] uSet) :
    ∃ row, workRows.lookup c = some row ∧ row 0 = .ptr nd ∧ row 1 = .nil ∧
      PageTree childAddr tickets pg p nd pSet ∧ pSet ⊆ pg.keys ∧ uSet = pSet := by
  cases hw with
  | single row lk h0 h1 ht hsub => exact ⟨row, lk, h0, h1, ht, hsub, rfl⟩
  | cons _ _ _ _ _ _ _ _ htail => cases htail

/-- Full bottom-up page builder theorem matching `RecordKeys.Page.build` with real hardware
`.release` of the state cell and every intermediate work-list cell. -/
theorem buildPage12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets restFrame : Rows 12} {itHead : ℕ}
    {fallback : RecordKeys.Item α} {xs : List (RecordKeys.Item α)} {itAddrs : List ℕ}
    (s : Store PageRegs 12)
    (hheap : s.heap = restFrame)
    (htkF : ∀ i r, tickets.lookup i = some r → restFrame.lookup i = some r)
    (hit : ItemOwned12 childAddr tickets restFrame xs (.ptr itHead) itAddrs)
    (r0 : s.reg (pReg 0) = .ptr itHead)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ (t : Store PageRegs 12) (pg : Rows 12) (rootNd : ℕ) (arenaList : List ℕ),
      buildPage12.Runs s t (600 * xs.length) (s.size + 8 * xs.length) ∧
      t.heap = pg ∪ restFrame ∧ pg.Disjoint restFrame ∧
      PageAt12 childAddr tickets pg (RecordKeys.Page.build fallback xs).ret rootNd (t.reg (pReg 15)) arenaList ∧
      t.reg (pReg 0) = .ptr rootNd ∧
      t.reg (pReg 19) = .nil := by
  have hxsGe1 : 1 ≤ xs.length := by cases hit; simp
  -- 1. pReg 15 := .nil
  let s1 := s.put (pReg 15) .nil
  have hev1 : (assign (.clear (pReg 15)) : Script PageRegs 12).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, s1]
  have hrun1 : ((assign (.clear (pReg 15)) : Script PageRegs 12).code (pReg 17)).Runs s s1 2 s.size :=
    ((assign (.clear (pReg 15)) : Script PageRegs 12).sound (pReg 17) hev1).1.mono
      (by simp [Script.cost, assign]) le_rfl
  -- 2. alloc stAddr into pReg 18
  let stAddr := s1.heap.keys.sup Nat.succ
  have hstFresh : stAddr ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hstNotF : stAddr ∉ restFrame := fun m => hstFresh (by rw [hheap]; exact Finmap.mem_keys.mpr m)
  have hs1Sz : s1.size = s.size := rfl
  have hrun2 := DCH.Unified.Barrier.allocReg_runs s1 (pReg 18)
  let stRow0 : Fin 12 → Word := fun _ => .nil
  let s2 : Store PageRegs 12 := ⟨Function.update s1.reg (pReg 18) (.ptr stAddr), s1.heap.insert stAddr stRow0⟩
  have hs2Sz : s2.size = s.size + 1 := by
    change (s.heap.insert stAddr stRow0).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert_eq, Finset.card_insert_of_notMem hstFresh]
  have hs2Heap : s2.heap = ((∅ : Rows 12).insert stAddr stRow0) ∪ restFrame := by
    change s.heap.insert stAddr stRow0 = _
    rw [hheap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = stAddr
    · subst k
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · have hnot : k ∉ (∅ : Rows 12).insert stAddr stRow0 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      rw [Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right hnot]
  -- 3. buildTips12
  obtain ⟨s3, pg1, work1, arena1, workCells1, stRow1, ps1, workHead1, workTail1, workSet1,
      hrunTips, hs3Sz0, hs3Heap, hstNotW1, hstNotP1, hdisWP1, hdisWF1, hdisPF1,
      hpgKeys1, hndAr1, hspAr1, hwkKeys1, hwl1, hcov1, hmap1, hst1_0,
      hs3R15, hs3R18, hs3R19⟩ :=
    buildTips12_runs s2 hs2Heap hstNotF hit
      (by simp [s2, s1, Store.put, pReg_ne (by decide : (0 : Fin 20) ≠ 18), pReg_ne (by decide : (0 : Fin 20) ≠ 15), r0])
      (by simp [s2, s1, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 18)])
      (by simp [s2])
      (by simp [s2, s1, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 18), pReg_ne (by decide : (19 : Fin 20) ≠ 15), r19])
  have hps1Len : ps1.length = xs.length := by
    have := congrArg List.length hmap1; simpa using this
  have hps1Ne : ps1 ≠ [] := by intro he; rw [he] at hps1Len; simp at hps1Len; omega
  -- 4. collapseCheck12
  obtain ⟨s4, hrunChk, hs4Heap, hs4Sz, hs4R14, hs4R15, hs4R18, hs4R19⟩ :=
    collapseCheck12_runs s3 hps1Ne hs3Heap hstNotW1 hwl1 hst1_0 hs3R18 hs3R19
  -- 5. collapseLoop12
  obtain ⟨s5, pg, workF, arenaList, stRowF, cFinal, rootNd,
      hrunCol, hs5Sz, hs5Heap, hstNotWF, hstNotPF, hdisWPF, hdisWFF, hdisPF,
      hpgKeys, hndAr, hspAr, hwkKeysF, hwlF, hstF0, hs5R15, hs5R18, hs5R19⟩ :=
    collapseLoop12_runs (.tip fallback) htkF xs.length s4 hps1Len hxsGe1
      (hs4Heap.trans hs3Heap) hstNotW1 hstNotP1 hstNotF hdisWP1 hdisWF1 hdisPF1
      hpgKeys1 hndAr1 hspAr1 hwkKeys1 hwl1 hcov1 hst1_0 hs4R14 (hs4R15.trans hs3R15) hs4R18 hs4R19
  -- 6. read cFinal := st[0], rootNd := cFinal[0], free cFinal, free stAddr
  obtain ⟨cfRow, hlkCF, hcf0, _, hptFinal, _, _⟩ := hwlF.of_singleton
  have hcfInW : cFinal ∈ workF := Finmap.mem_of_lookup_eq_some hlkCF
  have hcfNeSt : cFinal ≠ stAddr := fun eq => hstNotWF (eq ▸ hcfInW)
  have hcfNotP : cFinal ∉ pg := fun m => hdisWPF cFinal hcfInW m
  have hcfNotF : cFinal ∉ restFrame := fun m => hdisWFF cFinal hcfInW m
  have hlkSt5 : s5.heap.lookup stAddr = some stRowF := by
    rw [hs5Heap, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
  have hlkCF5 : s5.heap.lookup cFinal = some cfRow := by
    have hnotSt : cFinal ∉ (∅ : Rows 12).insert stAddr stRowF := fun m => (Finmap.mem_insert.mp m).elim hcfNeSt Finmap.notMem_empty
    rw [hs5Heap, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_left hcfInW, hlkCF]
  let s6 := (s5.put (pReg 1) (.ptr cFinal)).put (pReg 0) (.ptr rootNd)
  have hev6 : (ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 0 (pReg 0)] : Script PageRegs 12).exec s5 = some s6 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs5R18, hlkSt5, hstF0, hlkCF5, hcf0, s6]
  have hrun6 : ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 0 (pReg 0)] : Script PageRegs 12).code (pReg 17)).Runs
      s5 s6 4 s5.size :=
    ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 0 (pReg 0)] : Script PageRegs 12).sound (pReg 17) hev6).1.mono
      (by simp [Script.cost, ops]) le_rfl
  have hs6R1 : s6.reg (pReg 1) = .ptr cFinal := by
    simp [s6, Store.put, pReg_ne (by decide : (1 : Fin 20) ≠ 0)]
  have hrun7 := DCH.Unified.Barrier.freeReg_runs s6 (pReg 1) hs6R1 (Finmap.mem_of_lookup_eq_some hlkCF5)
  let s7 : Store PageRegs 12 := ⟨s6.reg, s6.heap.erase cFinal⟩
  have hs7R18 : s7.reg (pReg 18) = .ptr stAddr := by
    simp [s7, s6, Store.put, pReg_ne (by decide : (18 : Fin 20) ≠ 0),
      pReg_ne (by decide : (18 : Fin 20) ≠ 1), hs5R18]
  have hstIn7 : stAddr ∈ s7.heap :=
    Finmap.mem_erase.mpr ⟨hcfNeSt.symm, Finmap.mem_of_lookup_eq_some hlkSt5⟩
  have hrun8 := DCH.Unified.Barrier.freeReg_runs s7 (pReg 18) hs7R18 hstIn7
  let t : Store PageRegs 12 := ⟨s7.reg, s7.heap.erase stAddr⟩
  have htHeap : t.heap = pg ∪ restFrame := by
    change (s5.heap.erase cFinal).erase stAddr = _
    rw [hs5Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hks : k = stAddr
    · subst k
      rw [Finmap.lookup_erase, Finmap.lookup_union_right hstNotPF, Finmap.lookup_eq_none.mpr hstNotF]
    · rw [Finmap.lookup_erase_ne hks]
      by_cases hkc : k = cFinal
      · subst k
        rw [Finmap.lookup_erase, Finmap.lookup_union_right hcfNotP, Finmap.lookup_eq_none.mpr hcfNotF]
      · have hnotSt : k ∉ (∅ : Rows 12).insert stAddr stRowF := fun m => (Finmap.mem_insert.mp m).elim hks Finmap.notMem_empty
        have hnotW : k ∉ workF := fun m => by
          have := Finmap.mem_keys.mpr m; rw [hwkKeysF] at this; simp [hkc] at this
        rw [Finmap.lookup_erase_ne hkc, Finmap.lookup_union_right hnotSt, Finmap.lookup_union_right hnotW]
  have hs6Sz : s6.size = s5.size := rfl
  have hs7Sz : s7.size ≤ s5.size := by
    change (s5.heap.erase cFinal).keys.card ≤ s5.heap.keys.card
    exact Finset.card_le_card fun k hk => Finmap.mem_keys.mpr (Finmap.mem_erase.mp (Finmap.mem_keys.mp hk)).2
  have hsz5 : s5.size = s.size + 1 + 4 * xs.length + 4 * (xs.length - 1) := by omega
  have hrun78 : (Routine.seq (pReg 17) (Barrier.freeReg (pReg 1)) (Barrier.freeReg (pReg 18))).Runs s6 t 3 s5.size :=
    (Routine.seq_runs (pReg 17) hrun7 hrun8).mono (by omega) (by rw [hs6Sz]; omega)
  have hrun678 : (Routine.seq (pReg 17) ((ops [.read (pReg 18) 0 (pReg 1), .read (pReg 1) 0 (pReg 0)]).code (pReg 17))
      (.seq (pReg 17) (Barrier.freeReg (pReg 1)) (Barrier.freeReg (pReg 18)))).Runs s5 t 8 (s.size + 8 * xs.length) :=
    (Routine.seq_runs (pReg 17) hrun6 hrun78).mono (by omega) (by omega)
  have hrunCol' : (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17)
      (.seq (pReg 17) pairPass12 collapseCheck12)).Runs s4 s5 (420 * (xs.length - 1) + 1) (s.size + 8 * xs.length) :=
    hrunCol.mono le_rfl (by omega)
  have hrunChk' : collapseCheck12.Runs s3 s4 10 (s.size + 8 * xs.length) :=
    hrunChk.mono le_rfl (by omega)
  have hrunTips' : buildTips12.Runs s2 s3 (135 * xs.length + 20) (s.size + 8 * xs.length) :=
    hrunTips.mono le_rfl (by omega)
  have hrun2' : (Barrier.allocReg (pReg 18)).Runs s1 s2 1 (s.size + 8 * xs.length) :=
    hrun2.mono le_rfl (by rw [hs1Sz]; omega)
  have hrunAll : buildPage12.Runs s t (600 * xs.length) (s.size + 8 * xs.length) :=
    (Routine.seq_runs (pReg 17) hrun1
      (Routine.seq_runs (pReg 17) hrun2'
        (Routine.seq_runs (pReg 17) hrunTips'
          (Routine.seq_runs (pReg 17) hrunChk'
            (Routine.seq_runs (pReg 17) hrunCol' hrun678))))).mono
      (by omega) (by omega)
  have hbuildEq : (RecordKeys.Page.build fallback xs).ret =
      (RecordKeys.Page.collapse (.tip fallback) (ps1.map Prod.fst)).ret := by
    rw [hmap1]; rfl
  have htR15 : t.reg (pReg 15) = Arena.front arenaList .nil := by
    simp [t, s7, s6, Store.put, pReg_ne (by decide : (15 : Fin 20) ≠ 0),
      pReg_ne (by decide : (15 : Fin 20) ≠ 1), hs5R15]
  exact ⟨t, pg, rootNd, arenaList, hrunAll, htHeap, hdisPF,
    ⟨by rw [hbuildEq]; exact hptFinal, hpgKeys, hndAr, hspAr, htR15⟩,
    by simp [t, s7, s6, Store.put],
    by simp [t, s7, s6, Store.put, pReg_ne (by decide : (19 : Fin 20) ≠ 0),
      pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs5R19]⟩

end DCH.Unified.Bootstrap.PolyPageEdit
