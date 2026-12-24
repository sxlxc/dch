module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Inventory

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Row)
open GuardWindowBridge.Schedule
open scoped Classical

def newItem (s : WireStore) (e : Event) (q : Edges) (ps : List Item) : Item :=
  ⟨e,q,s.heap.keys.sup Nat.succ,optPtr (sideIds ps q.source.side).getLast?⟩

def publishItem (s : WireStore) (e : Event) (q : Edges) (ps : List Item) :=
  publish s e q (sideIds ps q.source.side).getLast? (boxIds ps).getLast?

theorem boxIds_append (ps : List Item) (p : Item) :
    boxIds (ps++[p]) = boxIds ps ++ [p.event.query.sep] := by
  simp [boxIds,boxTape,Item.box]

set_option linter.unusedSimpArgs false in
theorem publish_box {s : WireStore} {e : Event} {q : Edges} {ps : List Item}
    (h : s.reg 1 = front (boxIds ps)) :
    let p := newItem s e q ps
    let t := publishItem s e q ps
    t.reg 1 = front (boxIds (ps++[p])) ∧ t.reg 2 = optPtr (boxIds (ps++[p])).getLast? := by
  intro p t
  have w := append_regs s (boxIds ps) e.query.sep (head:=1) (tail:=2) (f:=6) h (by decide)
  rw [boxIds_append,List.getLast?_concat]
  change t.reg 1 = _ ∧ t.reg 2 = .ptr e.query.sep
  cases b : q.source.side <;> cases hs : (sideIds ps false).getLast? <;> cases ht : (sideIds ps true).getLast? <;>
    cases hb : (boxIds ps).getLast? <;>
    simpa [-List.getLast?_eq_none_iff,t,publishItem,publish,appendResult,allocated,edgeRegs,Store.put,
      siteHeadReg,siteTailReg,b,hs,ht,hb,p,newItem] using w

set_option linter.unusedSimpArgs false in
theorem publish_side {s : WireStore} {e : Event} {q : Edges} {ps : List Item}
    (h : ∀ b, s.reg (siteHeadReg b) = front (sideIds ps b))
    (l : ∀ b, s.reg (siteTailReg b) = optPtr (sideIds ps b).getLast?) :
    let p := newItem s e q ps
    let t := publishItem s e q ps
    ∀ b, t.reg (siteHeadReg b) = front (sideIds (ps++[p]) b) ∧
      t.reg (siteTailReg b) = optPtr (sideIds (ps++[p]) b).getLast? := by
  intro p t b
  rw [sideIds_append]
  have pol : p.site.polarity = q.source.side := rfl
  rw [pol]
  by_cases eq : q.source.side = b
  · have w := append_regs s (sideIds ps b) p.site.addr (head:=siteHeadReg b)
      (tail:=siteTailReg b) (f:=1) (h b) (by cases b <;> decide)
    rw [ite_eq_left eq,List.getLast?_concat]
    cases b <;> cases hs : (sideIds ps false).getLast? <;> cases ht : (sideIds ps true).getLast? <;>
      cases hb : (boxIds ps).getLast? <;>
      simpa [-List.getLast?_eq_none_iff,t,publishItem,publish,appendResult,allocated,edgeRegs,Store.put,
        siteHeadReg,siteTailReg,eq,hs,ht,hb,p,newItem,Item.site,Edges.site,optPtr] using w
  · rw [ite_eq_right eq,List.append_nil]
    have w := And.intro (h b) (l b)
    cases b <;> cases d : q.source.side <;> try contradiction
    all_goals cases hs : (sideIds ps false).getLast? <;> cases ht : (sideIds ps true).getLast? <;>
      cases hb : (boxIds ps).getLast? <;>
      simpa [-List.getLast?_eq_none_iff,t,publishItem,publish,appendResult,allocated,edgeRegs,Store.put,
        siteHeadReg,siteTailReg,d,hs,ht,hb] using w

set_option linter.unusedSimpArgs false in
theorem publish_control (s : WireStore) (e : Event) (q : Edges) (ps : List Item) :
    (publishItem s e q ps).reg 0 = e.row 3 ∧ (publishItem s e q ps).reg 8 = s.reg 8 := by
  cases b : q.source.side <;> cases hs : (sideIds ps false).getLast? <;> cases ht : (sideIds ps true).getLast? <;>
    cases hb : (boxIds ps).getLast? <;>
    simp [-List.getLast?_eq_none_iff,publishItem,publish,appendResult,allocated,edgeRegs,Store.put,siteHeadReg,siteTailReg,b,hs,ht,hb]

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
