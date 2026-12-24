module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open Splitter (firstPtr)
namespace Fusion

/-- A joined splitter saves the two open fragments and the packet cursor in
the wrapper. The wrapper can be released once these reads finish. -/
structure PackedFields (j : Job) (v : Splitter.ClosedTree.Regs) : Prop where
  root : v 0 = j.left.root
  first : v 24 = j.left.first
  last : v 25 = j.left.last
  root' : v 7 = j.right.root
  first' : v 8 = j.right.first
  last' : v 9 = j.right.last
  packet : v 11 = firstPtr j.mid

structure ReversePorts (s : State) (j : Job) : Prop where
  lo : saved s (arg 0) = .ptr j.revLo.addr
  hi : saved s (arg 1) = .ptr j.revHi.addr
  first : saved s (arg 5) = j.first
  stop : saved s (arg 6) = j.stop
  startL : saved s (arg 2) = j.startL
  startR : saved s (arg 4) = j.startR

def gather : Step R_tp 10 := .seqList [
  .copy (slot (arg 3)) (port 0),.read (port 0) 4 (port 1),.read (port 0) 1 (slot (arg 3)),
  .read (port 1) 0 (port 2),.read (port 1) 1 (port 3),.read (port 1) 2 (port 4),
  .read (port 1) 4 (port 5),.read (port 1) 5 (port 6),.read (port 1) 6 (port 7),
  .read (port 1) 8 (port 8),.clear (port 9)]

structure Gathered (s : State) (j : Job) (i n : ℕ) : Prop extends ReversePorts s j where
  site : s.reg (port 0) = .ptr i
  header : s.reg (port 1) = .ptr n
  root : s.reg (port 2) = j.left.root
  left : s.reg (port 3) = j.left.first
  right : s.reg (port 4) = j.left.last
  root' : s.reg (port 5) = j.right.root
  left' : s.reg (port 6) = j.right.first
  right' : s.reg (port 7) = j.right.last
  packet : s.reg (port 8) = firstPtr j.mid
  zero : s.reg (port 9) = .nil

variable {s : State} {j : Job} {z : SiteData} {v : Splitter.ClosedTree.Regs} {p w : Word} {n : ℕ}

theorem gather_runs (cur : saved s (arg 3) = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p w)) (handle : z.handle = .ptr n)
    (hdr : s.heap.lookup n = some (SplitterFast.snap v true)) (fields : PackedFields j v)
    (args : ReversePorts s j) :
    ∃ t, (gather.toRoutine (port 27)).Runs s t 21 s.size ∧ t.heap = s.heap ∧
      Gathered t j z.addr n ∧ saved t (arg 3) = w ∧ saved t (cell 25) = saved s (cell 25) ∧
      (∀ k, k ≠ arg 3 → saved t k = saved s k) := by
  let a := ((s.put (port 0) (.ptr z.addr)).put (port 1) (.ptr n)).put (slot (arg 3)) w
  let b := (((a.put (port 2) (v 0)).put (port 3) (v 24)).put (port 4) (v 25)).put (port 5) (v 7)
  let t := (((b.put (port 6) (v 8)).put (port 7) (v 9)).put (port 8) (v 11)).put (port 9) .nil
  have h : siteRow z p w .nil .nil .nil 4 = .ptr n := handle
  rw [reg_saved] at cur
  have ev : gather.exec s = some t := by
    simp +decide [gather,Step.seqList,Step.exec,Store.put,cur,lk,h,hdr,t,b,a]
    rfl
  have keep (k) (d : k ≠ arg 3) : saved t k = saved s k := by
    have n : slot k ≠ slot (arg 3) := slots_ne (fun e => d (Fin.ext e))
    simp only [reg_saved,t,b,a,Store.put,Function.update_of_ne (apart _ _),Function.update_of_ne n]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,keep _ (by decide),keep⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨l,r,x,y,u,v⟩ := args
      constructor <;> rw [keep _ (by decide)] <;> assumption
    all_goals simp +decide [t,b,a,Store.put,fields.root,fields.first,
      fields.last,fields.root',fields.first',fields.last',fields.packet]
  simp only [reg_saved,t,b,a,Store.put,Function.update_of_ne (apart _ _),Function.update_self]

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
