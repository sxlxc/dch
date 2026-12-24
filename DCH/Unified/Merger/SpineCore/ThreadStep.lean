module
public import DCH.Unified.Merger.SpineCore.ThreadInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

/-- Ports 1 and 2 are the active and waiting archives. Port 3 trails the
last emitted plain site. Ports 0 and 9 retain the public packet and root. -/
def storeNext (src : Fin 16) : Micro := .ifEq 3 8 .skip (.write 3 8 src)
def dispatch : Micro := .seqList [.copy 1 3,.ifEq 5 6
  (.seq (.copy 2 1) (.copy 4 2)) (.copy 4 1)]
def emit : Micro := .seq (.read 1 3 5) (.seq (.read 5 0 5)
  (.seq (storeNext 1) (.seq (.write 1 7 3) dispatch)))
def tick : Micro := .seq (.read 1 1 4) (.seq (.read 1 5 5)
  (.ifEq 5 8 emit (.copy 4 1)))
def walk : Code := repeatWhileNeq 1 8 8 (tick.toRoutine 8)
def loop : Code := .seq 8 walk ((storeNext 8).toRoutine 8)

structure At (s : Mem) (p : Option ℕ) (xs ys : List SiteData) (tape root : Word) : Prop where
  a : s.reg 1 = ptr xs
  b : s.reg 2 = ptr ys
  c : s.reg 3 = optPtr p
  zero : s.reg 6 = .scalar 0
  nil : s.reg 8 = .nil
  report : s.reg 0 = tape
  top : s.reg 9 = root

variable {s : Mem} {xs ys : List SiteData} {p : Option ℕ} {z : SiteData}
  {tape root : Word} {r q : Row}

theorem store_exec (i : Fin 16) (nil : s.reg 8 = .nil) (cur : s.reg 3 = optPtr p)
    (mem : Valid s.heap p) : (storeNext i).exec s =
      some {s with heap := updField s.heap p 8 (s.reg i)} := by
  cases p with
  | none => simp [storeNext,Step.exec,nil,cur,optPtr]
  | some j =>
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (mem j rfl))
    simp [storeNext,Step.exec,nil,cur,optPtr,lk,updField]

theorem skip_exec (a : At s p (z::xs) ys tape root) (owned : z.owner ≠ none)
    (lk : s.heap.lookup z.addr = some r) (nxt : r 1 = ptr xs)
    (own : r 5 = optPtr (z.owner.map OwnerRec.addr)) :
    ∃ t, tick.exec s = some t ∧ At t p xs ys tape root ∧ t.heap = s.heap := by
  have cur : s.reg 1 = .ptr z.addr := a.a
  obtain ⟨o,eq⟩ := Option.ne_none_iff_exists'.mp owned
  refine ⟨((s.put 4 (ptr xs)).put 5 (.ptr o.addr)).put 1 (ptr xs),?_,
    ⟨rfl,a.b,a.c,a.zero,a.nil,a.report,a.top⟩,rfl⟩
  simp +decide [tick,Step.exec,Store.put,cur,lk,nxt,own,eq,optPtr,a.nil]

theorem emit_exec (a : At s p (z::xs) ys tape root) (free : z.owner = none)
    (mem : Valid s.heap p) (lk : s.heap.lookup z.addr = some r)
    (nxt : r 1 = ptr xs) (hi : r 3 = .ptr z.hi.addr)
    (own : r 5 = optPtr (z.owner.map OwnerRec.addr))
    (rd : s.heap.lookup z.hi.addr = some q) (kind : q 0 = .scalar z.hi.kind.code) :
    ∃ t, tick.exec s = some t ∧ At t (some z.addr) (turn z xs ys).1 (turn z xs ys).2 tape root ∧
      t.heap = joinAt s.heap p z.addr := by
  have cur : s.reg 1 = .ptr z.addr := a.a
  let u := (((s.put 4 (ptr xs)).put 5 .nil).put 5 (.ptr z.hi.addr)).put 5 (q 0)
  have pre : tick.exec s = ((storeNext 1).exec u).bind
      (Step.exec (.seq (.write 1 7 3) dispatch)) := by
    simp +decide [tick,emit,Step.exec,Store.put,cur,lk,nxt,own,free,optPtr,a.nil,hi,rd,u]
  rw [pre,store_exec (s:=u) 1 a.nil a.c mem,Option.bind_some]
  let k := updField s.heap p 8 (.ptr z.addr)
  have m : z.addr ∈ k.keys := by
    unfold k;rw [updField_keys];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  let v : Mem := ⟨u.reg,joinAt s.heap p z.addr⟩
  have w : (Step.write 1 7 3).exec {u with heap := updField u.heap p 8 (u.reg 1)} = some v := by
    change (Step.write 1 7 3).exec {u with heap := updField s.heap p 8 (s.reg 1)} = _
    rw [cur]
    change (Step.write 1 7 3).exec {u with heap := k} = _
    have one : u.reg 1 = .ptr z.addr := cur
    have three : u.reg 3 = optPtr p := a.c
    change _ = some (⟨u.reg,updField k (some z.addr) 7 (optPtr p)⟩ : Mem)
    simp [Step.exec,one,three,hit,updField]
  rw [Step.exec,w,Option.bind_some]
  have five : v.reg 5 = .scalar z.hi.kind.code := kind
  have six : v.reg 6 = .scalar 0 := a.zero
  cases e : z.hi.kind
  · refine ⟨((v.put 3 (v.reg 1)).put 1 (v.reg 2)).put 2 (v.reg 4),?_,
      by rw [turn,ite_eq_left e];exact ⟨a.b,rfl,cur,a.zero,a.nil,a.report,a.top⟩,rfl⟩
    simp +decide [dispatch,Step.seqList,Step.exec,Store.put,five,six,e,Kind.code]
  all_goals
    refine ⟨(v.put 3 (v.reg 1)).put 1 (v.reg 4),?_,
      by simp only [turn,e,reduceCtorEq,ite_false];exact ⟨rfl,a.b,cur,a.zero,a.nil,a.report,a.top⟩,rfl⟩
    simp +decide [dispatch,Step.seqList,Step.exec,Store.put,five,six,e,Kind.code]

end DCH.Unified.Merger.SpineCore.Init
