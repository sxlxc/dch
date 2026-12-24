module

public import DCH.Unified.Merger.MergerInit.Cursors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Selection

open Gaps Machine

def bandRow (l h prev last : Word) : Row := Function.update (directoryRow l h prev) 3 last
def entryRow (l h prev x link : Word) : Row := Function.update (bandRow l h prev x) 9 link

def finish : Step 16 10 := .seqList [.read 1 0 3,.read 1 1 4,.read 1 2 1,
  .alloc 15,.write 15 0 3,.write 15 1 4,.write 15 2 10,.write 15 3 11,.copy 15 10,.clear 11]

def insert : Step 16 10 := .seqList [.read 0 3 5,.read 0 0 6,.read 0 1 7,.read 0 2 0,
  .alloc 15,.write 15 0 6,.write 15 1 7,.write 15 2 11,.write 15 3 5,.write 15 9 12,
  .copy 15 11,.copy 15 12,.copy 7 2]

def skip (take : Bool) : Step 16 10 :=
  if take then .seq (.read 0 1 2) (.read 0 2 0) else .read 0 2 0

theorem append_entry {h : Rows 10} {i : ℕ} {r : Row} {p q : Word} {xs : List Exit} {m : Marker}
    (a : Entries h p xs q) (lk : h.lookup i = some r)
    (l : column h (r 0) m.left) (u : column h (r 1) m.right) (e : r 2 = q) :
    Entries h p (xs ++ [m.exits]) (.ptr i) := by
  obtain ⟨x,b,c⟩ := l
  obtain ⟨y,d,f⟩ := u
  induction a with
  | nil =>
    rw [← e];exact .cons lk b d c f (.nil _)
  | cons z a l r s _ ih => exact .cons z a l r s (ih e)

variable {s : Mem} {f : Rows 10} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

theorem finish_runs (a : Ready f s (g::gs) ms p bs xs) :
    ∃ t, Run (lift (finish.toRoutine 8)) s t 19 (s.size+1) ∧
      Ready f t gs ms p (bs ++ [⟨g.lo,g.hi,xs⟩]) [] := by
  have peek : ∃ i r, s.reg 1 = .ptr i ∧ f.lookup i = some r ∧ column f (r 0) g.lo ∧
      column f (r 1) g.hi ∧ Bounds f (r 2) gs := by
    generalize e : s.reg 1 = w
    have b := a.bounds;rw [e] at b
    cases b with | cons l x y z => exact ⟨_,_,rfl,l,x,y,z⟩
  obtain ⟨i,r,head,rd,lo,hi,tail⟩ := peek
  let j := s.heap.keys.sup Nat.succ
  let v := bandRow (r 0) (r 1) (s.reg 10) (s.reg 11)
  let u := (((((s.put 3 (r 0)).put 4 (r 1)).put 1 (r 2)).put 15 (.ptr j)).put 10 (.ptr j)).put 11 .nil
  let t : Mem := ⟨u.reg,s.heap.insert j v⟩
  have lk := a.mem.inc _ _ rd
  have exec : finish.exec s = some t := by
    simp +decide [finish,Step.seqList,Step.exec,head,lk,t,u,j,v,bandRow,directoryRow,Store.put]
  have fresh : j ∉ s.heap := fresh_notMem_heap _
  have more : HeapSub s.heap t.heap := grow fresh
  have inc : HeapSub f t.heap := fun _ _ l => more _ _ (a.mem.inc _ _ l)
  obtain ⟨l,b,c⟩ := col_mono lo inc
  obtain ⟨k,d,e⟩ := col_mono hi inc
  have stored : t.heap.lookup j = some v := Finmap.lookup_insert _
  have ptr : t.reg 10 = .ptr j := by simp +decide [t,u,Store.put]
  refine ⟨t,bank (Step.sound _ _ exec).1,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · rw [ptr,show t.reg 12 = s.reg 12 by simp +decide [t,u,Store.put]]
    exact a.mem.band fresh (by simp [v,bandRow,directoryRow])
  · rw [ptr]
    exact .snoc stored (by simpa [v,bandRow,directoryRow] using b)
      (by simpa [v,bandRow,directoryRow] using d) c e
      (by simpa [v,bandRow] using a.entries.mono more)
      (by simpa [v,bandRow,directoryRow] using a.rows.mono more)
  · rw [show t.reg 11 = .nil by simp [t,u,Store.put]];exact .nil _
  · simp +decide [t,u,Store.put,a.nil]
  · simp +decide [t,u,Store.put,a.lt]
  · simpa +decide [t,u,Store.put] using tail
  · simpa +decide [t,u,Store.put] using a.stream
  simpa +decide [t,u,Store.put] using a.last

theorem peek (a : Candidates f (s.reg 0) (m::ms)) :
    ∃ i r, s.reg 0 = .ptr i ∧ f.lookup i = some r ∧ column f (r 3) m.origin ∧
      column f (r 0) m.left ∧ column f (r 1) m.right ∧ Candidates f (r 2) ms := by
  generalize s.reg 0 = w at *
  cases a with | cons l x y z w => exact ⟨_,_,rfl,l,x,y,z,w⟩

theorem insert_runs (a : Ready f s gs (m::ms) p bs xs) :
    ∃ t, Run (lift (insert.toRoutine 8)) s t 25 (s.size+1) ∧
      Ready f t gs ms (some m.right) bs (xs ++ [m.exits]) := by
  obtain ⟨i,r,head,rd,_,lo,hi,tail⟩ := peek a.stream
  let j := s.heap.keys.sup Nat.succ
  let v := entryRow (r 0) (r 1) (s.reg 11) (r 3) (s.reg 12)
  let u := (((((((s.put 5 (r 3)).put 6 (r 0)).put 7 (r 1)).put 0 (r 2)).put 15 (.ptr j)).put 11
    (.ptr j)).put 12 (.ptr j)).put 2 (r 1)
  let t : Mem := ⟨u.reg,s.heap.insert j v⟩
  have lk := a.mem.inc _ _ rd
  have exec : insert.exec s = some t := by
    simp +decide [insert,Step.seqList,Step.exec,head,lk,t,u,j,v,entryRow,bandRow,directoryRow,Store.put]
  have fresh : j ∉ s.heap := fresh_notMem_heap _
  have more : HeapSub s.heap t.heap := grow fresh
  have inc : HeapSub f t.heap := fun _ _ l => more _ _ (a.mem.inc _ _ l)
  have stored : t.heap.lookup j = some v := Finmap.lookup_insert _
  refine ⟨t,bank (Step.sound _ _ exec).1,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · rw [show t.reg 12 = .ptr j by simp +decide [t,u,Store.put],
      show t.reg 10 = s.reg 10 by simp +decide [t,u,Store.put]]
    exact a.mem.entry fresh (by simp [v,entryRow])
  · rw [show t.reg 10 = s.reg 10 by simp +decide [t,u,Store.put]];exact a.rows.mono more
  · rw [show t.reg 11 = .ptr j by simp +decide [t,u,Store.put]]
    exact append_entry (a.entries.mono more) stored
      (by simpa [v,entryRow,bandRow,directoryRow] using col_mono lo inc)
      (by simpa [v,entryRow,bandRow,directoryRow] using col_mono hi inc)
      (by simp [v,entryRow,bandRow,directoryRow])
  · simp +decide [t,u,Store.put,a.nil]
  · simp +decide [t,u,Store.put,a.lt]
  · simpa +decide [t,u,Store.put] using a.bounds
  · simpa +decide [t,u,Store.put] using tail
  simpa +decide [t,u,Store.put,Previous] using hi

end Selection
end DCH.Unified.Merger.MergerInit
