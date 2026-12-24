module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Program

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical

def edgeRegs (s : WireStore) (e : Event) (q : Edges) : WireStore :=
  let t := (((s.put 7 (.ptr e.query.sep)).put 9 (.ptr q.a.cache)).put 10 (.ptr q.b.cache))
  let t := (t.put 11 (.ptr q.c.cache)).put 12 (.ptr q.d.cache)
  let u := ((t.put 13 (.ptr q.a.addr)).put 14 (.ptr q.b.addr)).put 15 (.ptr q.c.addr)
  let u := (u.put 16 (.ptr q.d.addr)).put 17 (.ptr q.a.node)
  u.put 18 (e.row 8)

theorem readEdges_exec {s : WireStore} {e : Event} {q : Edges}
    (a : q.Ready s.heap e) (cur : s.reg 0 = .ptr e.slot)
    (event : s.heap.lookup e.slot = some e.row) (sep : e.row 2 = .ptr e.query.sep)
    (divider : s.heap.lookup e.query.sep = some q.divider) :
    readEdges.exec s = some (edgeRegs s e q) := by
  obtain ⟨_,ca,pa⟩ := a.ca
  obtain ⟨_,cb,pb⟩ := a.cb
  obtain ⟨_,cc,pc⟩ := a.cc
  obtain ⟨_,cd,pd⟩ := a.cd
  obtain ⟨_,la,na⟩ := a.node
  simp +decide [readEdges,Step.seqList,Step.exec,Store.put,edgeRegs,cur,event,sep,
    divider,Edges.divider,ca,pa,cb,pb,cc,pc,cd,pd,la,na]

def allocated (s : WireStore) (e : Event) (q : Edges) : WireStore :=
  let i := s.heap.keys.sup Nat.succ
  let t := edgeRegs s e q
  let u := ((t.put 17 (bit q.source.side)).put 18 (q.site i).flags).put 19 (.ptr (i+4))
  let u := ((u.put 20 (.ptr (i+1))).put 21 (.scalar 0)).put 22 (.ptr (i+2))
  ⟨(u.put 23 (.ptr (i+3))).reg,
    insertRows s.heap (q.rows i (s.reg (siteTailReg q.source.side)) .nil)⟩

theorem lookup_insertRows {h : Heap} {rs : List (ℕ × Row)} {a : ℕ}
    (ne : a ∉ rs.map Prod.fst) : (insertRows h rs).lookup a = h.lookup a := by
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := not_or.mp (mt List.mem_cons.mpr ne)
    exact (ih tail).trans (Finmap.lookup_insert_of_ne _ head)

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem allocateSite_exec {s : WireStore} {e : Event} {q : Edges}
    (a : q.Ready s.heap e) :
    allocateSite.exec (edgeRegs s e q) = some (allocated s e q) := by
  let i := s.heap.keys.sup Nat.succ
  obtain ⟨r,lk,side⟩ := a.side
  have off (j : ℕ) (le : i ≤ j) : q.source.addr ≠ j := by
    intro eq
    have h := Finset.le_sup (f := Nat.succ)
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))
    change q.source.addr + 1 ≤ i at h
    omega
  have test : (.ptr q.a.node : Word) = e.row 8 ↔ q.east = false := by
    rw [a.src]
    cases h : q.east
    · simp [Edges.source,h]
    simp [Edges.source,h,a.distinct h]
  have bump (h : Heap) (k : ℕ) (r : Row) (eq : h.keys.sup Nat.succ = k) :
      (h.insert k r).keys.sup Nat.succ = k+1 := eq ▸ fresh_insert h r
  have start : s.heap.keys.sup Nat.succ = i := rfl
  have b1 (r : Row) := bump s.heap i r start
  have b2 (r u : Row) := bump _ (i+1) u (b1 r)
  have b3 (r u v : Row) := bump _ (i+2) v (b2 r u)
  have b4 (r u v w : Row) := bump _ (i+3) w (b3 r u v)
  have flags := q.site_flags i
  have f0 := off i le_rfl
  have f1 := off (i+1) (by omega)
  have f2 := off (i+2) (by omega)
  have f3 := off (i+3) (by omega)
  cases east : q.east <;> cases b : q.source.side <;>
    simp only [Edges.source,east,Bool.false_eq_true,ite_false,ite_true] at f0 f1 f2 f3
  all_goals
    rw [b] at flags side
    have src : q.source = (if q.east then q.c else q.a) := rfl
    have v := src
    rw [east] at v
    simp only [Bool.false_eq_true,ite_false,ite_true] at v
    have lk' := lk
    rw [v] at lk'
    rw [v] at b
  all_goals
    simp +decide [← flags,allocateSite,putLines,putBounds,putSite,Step.seqList,Step.exec,Store.put,
      edgeRegs,allocated,Edges.rows,insertRows,Edges.site,Edges.source,
      Edges.target,siteTailReg,bit,b,east,test,start,b1,b2,b3,b4,
      Finmap.lookup_insert_of_ne _ f0,Finmap.lookup_insert_of_ne _ f1,
      Finmap.lookup_insert_of_ne _ f2,Finmap.lookup_insert_of_ne _ f3,lk',side]
    all_goals
      constructor
      · funext f; fin_cases f <;> simp +decide [SiteData.flags]
      · congr 1 <;> try (funext f; fin_cases f <;> simp +decide [SiteData.flags,siteRow,lineRow,boundRow,Kind.code,optPtr])
        all_goals congr 1 <;> try (funext f; fin_cases f <;> simp +decide [lineRow,boundRow,Kind.code,optPtr])
        all_goals congr 1 <;> try (funext f; fin_cases f <;> simp +decide [lineRow,boundRow,Kind.code,optPtr])
        all_goals congr 1 <;> try (funext f; fin_cases f <;> simp +decide [lineRow,boundRow,Kind.code,optPtr])
        all_goals congr 1; (funext f; fin_cases f <;> simp +decide [lineRow,boundRow,Kind.code,optPtr])

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
