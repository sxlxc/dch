module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalesceCode
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackRead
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

def writeA : Step R_tp 10 := .seqList [
  .write (port 0) 0 (port 3),.write (port 0) 1 (port 4),.write (port 0) 4 (port 2),
  .write (port 0) 5 (port 8),.write (port 0) 6 (port 9),.write (port 0) 7 (port 9),
  .write (port 0) 8 (port 9),.write (port 0) 9 (port 1)]

def writeB : Step R_tp 10 := .seqList [
  .write (port 1) 0 (port 6),.write (port 1) 1 (port 7),.write (port 1) 2 (slot (arg 0)),
  .write (port 1) 3 (slot (arg 1)),.write (port 1) 4 (port 5),.write (port 1) 5 (slot (arg 5)),
  .write (port 1) 6 (slot (arg 6)),.write (port 1) 7 (slot (arg 2)),.write (port 1) 8 (slot (arg 4)),
  .write (port 1) 9 (slot (cell 25)),.copy (port 0) (slot (cell 25))]

def allocateSpan : Machine := .seq (port 27)
  ((Step.free (port 1)).toRoutine (port 27)) ((Step.alloc (port 1)).toRoutine (port 27))

def packJoined : Machine := .seq (port 27) (gather.toRoutine (port 27))
  (.seq (port 27) allocateSpan (.seq (port 27) (writeA.toRoutine (port 27)) (writeB.toRoutine (port 27))))

variable {s : State} {j : Job} {z : SiteData} {p w : Word} {n i : ℕ} {row : TieBookWrapper.Row}

theorem writeA_runs (data : Gathered s j z.addr n)
    (lk : s.heap.lookup z.addr = some (siteRow z p w)) (lo : z.lo = j.lo) (hi : z.hi = j.hi) :
    (writeA.toRoutine (port 27)).Runs s ⟨s.reg,s.heap.insert z.addr (j.a n)⟩ 15 s.size := by
  obtain ⟨⟨_,_,first,stop,_,_⟩,pos,hdr,root,l,r,_,_,_,pkt,nil⟩ := data
  apply (Step.sound writeA (port 27) ?_).1
  simp [writeA,Step.seqList,Step.exec,pos,hdr,root,l,r,pkt,nil,
    lk]
  congr 1
  funext k
  fin_cases k <;> simp +decide [siteRow,Job.a,lo,hi]

theorem writeB_runs (data : Gathered s j i n) (lk : s.heap.lookup n = some row) :
    let t : State := ⟨(s.put (slot (cell 25)) (.ptr i)).reg,s.heap.insert n (j.b (saved s (cell 25)))⟩
    (writeB.toRoutine (port 27)).Runs s t 21 s.size := by
  obtain ⟨⟨lo,hi,first,stop,l,r⟩,pos,hdr,_,_,_,root,x,y,_,nil⟩ := data
  rw [reg_saved] at lo hi l r first stop
  apply (Step.sound writeB (port 27) ?_).1
  simp [writeB,Step.seqList,Step.exec,pos,hdr,lo,hi,first,stop,l,r,root,x,y,
    lk,Store.put,reg_saved]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Follow the two facing lines into the opposite lane. Cache field 7
names the incident site. Field 6 returns the locator for the backwards scan. -/
def readSpan : Step R_tp 10 := .seqList [
  .read (slot (arg 3)) 2 (port 0),.read (slot (arg 3)) 3 (port 1),
  .read (port 0) 2 (port 2),.read (port 1) 2 (port 3),
  .read (port 2) 0 (port 4),.read (port 2) 1 (port 5),.read (port 3) 0 (port 6),
  .read (port 5) 7 (port 7),.read (port 6) 7 (port 8),
  .read (port 7) 2 (slot (arg 0)),.read (port 8) 3 (slot (arg 1)),
  .read (port 6) 6 (slot (arg 5)),.read (port 4) 6 (slot (arg 6)),
  .read (port 0) 4 (slot (arg 2)),.read (port 1) 4 (slot (arg 4))]

/-- Empty handles have no wrapper. Only joined wrappers carry tag 2. -/
def inspectHandle : Step R_tp 10 := .seqList [
  .read (slot (arg 3)) 4 (port 0),
  .ifEq (port 0) (slot (arg 9)) (.clear (port 1)) (.read (port 0) 9 (port 1)),
  .const 2 (port 2)]

/-- Reuse the archive link. Cell 31 holds the retained forward chain. -/
def retain : Step R_tp 10 := .seqList [
  .copy (slot (arg 3)) (port 0), .read (port 0) 1 (slot (arg 3)),
  .write (port 0) 1 (slot (cell 31)), .copy (port 0) (slot (cell 31))]

def consumeJoined : Machine := .seq (port 27) (readSpan.toRoutine (port 27)) packJoined
def regularBody : Machine := .seq (port 27) (inspectHandle.toRoutine (port 27))
  (DCH.Unified.JoinDelete.ifEq (port 1) (port 2) consumeJoined (retain.toRoutine (port 27)))

def reversedBody : Machine := DCH.Unified.JoinDelete.ifEq (port 0) (slot (arg 3))
  discardCuts classifyJob

def packBody : Machine := .seq (port 27)
  (DCH.Unified.JoinDelete.rRead (slot (arg 3)) 7 (port 0))
  (DCH.Unified.JoinDelete.ifEq (port 0) (slot (arg 9)) regularBody reversedBody)

def packLoop : Machine := DCH.Unified.JoinDelete.repeatWhileNeq
  (slot (arg 3)) (slot (arg 9)) (port 27) packBody

end Fusion

def packAllRoutine : Machine := .seq (port 27)
  ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)) Fusion.packLoop

end DCH.Unified.Merger.DisjointCoreTwoPhase
