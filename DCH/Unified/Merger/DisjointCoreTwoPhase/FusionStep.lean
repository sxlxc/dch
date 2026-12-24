module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLayer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open Splitter (Packet values firstPtr)
open DCH.Unified.JoinDelete
open Candidate
namespace Candidate

/-- Equality bounds for the reverse lane point at the inside endpoints
of the two crossing edges. The predecessor of the low endpoint is excluded. -/
def interval : Step R_tp 10 := .seqList [
  .read (slot (arg 0)) 4 (port 0),.read (port 0) 3 (port 1),
  .read (slot (arg 1)) 4 (port 0)]

def fromBounds (side : Bool) : Machine :=
  .seq (port 27) (interval.toRoutine (port 27)) (candidateRoutine (!side))

end Candidate

namespace Fusion

def prepare : Machine := .seq (port 27) (embed fetch) (stage.toRoutine (port 27))
def joinRound (side : Bool) : Machine := .seq (port 27) prepare
  (.seq (port 27) (fuseRoutine side) ((publish side).toRoutine (port 27)))

/-- Load the outside locators from the facing edges of the two equalities.
The vertices of the bounds themselves belong to the candidate lane. -/
def takeBand : Step R_tp 10 := .seqList [
  .read (port 0) 2 (slot (arg 0)),.read (port 0) 3 (slot (arg 1)),
  .read (slot (arg 0)) 2 (slot (arg 2)),.read (slot (arg 1)) 2 (slot (arg 3)),
  .read (slot (arg 2)) 0 (slot (arg 2)),.read (slot (arg 3)) 1 (slot (arg 3)),
  .read (slot (arg 2)) 6 (slot (arg 2)),.read (slot (arg 3)) 6 (slot (arg 3)),
  .copy (port 1) (slot (arg 4)),.copy (port 0) (slot (arg 7)),
  .read (port 0) 9 (slot (arg 8)),.clear (slot (arg 9))]

def directRound (side : Bool) : Machine := .seq (port 27) (takeBand.toRoutine (port 27))
  (.seq (port 27) (fromBounds side) (.seq (port 27)
    (rFree (slot (arg 7))) (rCopy (slot (arg 8)) (port 0))))

def round (side : Bool) : Machine := .seq (port 27) (rRead (port 0) 6 (slot (arg 9)))
  (ifEq (port 0) (slot (arg 9)) (directRound side) (joinRound side))

variable {s : State} {j : Job} {i n : ℕ} {w : Word} {h k g f : Heap}

theorem prepare_runs (cur : s.reg (port 0) = .ptr i)
    (p : Split s.heap ((k.insert i (j.a n)).insert n (j.b w)) f)
    (fi : i ∉ k) (fn : n ∉ k.insert i (j.a n)) (ok : j.Valid) (pkt : Packet h j.mid g)
    (sp : Split k j.parts g) :
    ∃ u, prepare.Runs s u 59 s.size ∧ Loaded s u j w ∧ f.Disjoint h ∧
      Pair (low u) j.left.items j.right.items j.left.phi j.right.phi
        j.left.heap j.right.heap (f ∪ g) (f ∪ h) j.mid := by
  obtain ⟨v,hp,a,b,sp',pk,d⟩ := unpack_frame fi fn p sp pkt
  obtain ⟨x,go,r,pair⟩ := fetch_runs (s:=low s) cur hp a b ok pk sp'
  obtain ⟨u,one,eq,bank⟩ := embed_runs go
  rw [← eq] at r pair
  obtain ⟨t,two,load,same⟩ := stage_runs r bank
  exact ⟨t,(Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size),
    load,d,same.symm ▸ pair⟩

theorem round_runs (side : Bool) (zero : saved s (arg 9) = .nil) (cur : s.reg (port 0) = .ptr i)
    (p : Split s.heap ((k.insert i (j.a n)).insert n (j.b w)) f)
    (fi : i ∉ k) (fn : n ∉ k.insert i (j.a n)) (ok : j.Valid) (pkt : Packet h j.mid g)
    (sp : Split k j.parts g) (seg : j.ready f) :
    ∃ t x y cost, (round side).Runs s t cost (s.size+j.room) ∧
      Result side j x y f ∧ Split t.heap (layer f j x y (saved s (cell 24)) (s.reg (port 1))) h ∧
      t.reg (port 0) = w ∧ t.reg (port 1) = .ptr y.addr ∧ saved t (cell 24) = .ptr x.addr ∧
      saved t (arg 9) = saved s (arg 9) ∧
      Preserved s t ∧ cost + siteReserve x + siteReserve y ≤ j.credit + j.charge := by
  obtain ⟨u,one,load,d,pair⟩ := prepare_runs cur p fi fn ok pkt sp
  have path : Segment (f ∪ h) (saved u (arg 6)) (saved u (arg 5)) j.vs.reverse := by
    rw [load.stop,load.first]
    exact Segment.mono seg fun _ _ lk => TieBookWrapper.leftRead lk
  obtain ⟨v,H,phi,y,c,two,tree,ptr,save,heap,dl,dr,fr,lo,hi,vs,cl,pol,shape,rep,cost⟩ :=
    fuseRoutine_runs side pair load.lo load.hi path ok.rev
  have a := (save (cell 22) (by decide)).trans load.low
  have b := (save (cell 23) (by decide)).trans load.high
  obtain ⟨t,m,three,hp,fresh,pos,keep,acc,nil,fixed⟩ :=
    publish_runs side a b ((save _ (by decide : arg 8 ≠ arg 7)).trans load.tail) phi H
  let x := j.forward side m (saved v (arg 7)) phi H
  have row : workRow y u = j.row y (s.reg (port 1)) := by
    rw [workRow,load.l,load.r,load.work];rfl
  rw [row] at heap
  rw [heap] at fresh
  rw [heap,save _ (by decide : cell 24 ≠ arg 7),load.acc] at hp
  have post : t.heap = layer (f ∪ h) j x y (saved s (cell 24)) (s.reg (port 1)) := hp
  obtain ⟨part,l,r,fy,fx⟩ := layer_split (x:=x) (y:=y) (a:=saved s (cell 24)) d dl dr fr fresh
  have run := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)
  have lookup : s.heap.lookup i = some (j.a n) := by
    have ne : i ≠ n := fun e => fn (Finmap.mem_insert.mpr (.inl e.symm))
    exact p.read ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _))
  have start : (rRead (port 0) 6 (slot (arg 9))).Runs s s 1 s.size := by
    have step := rRead_runs s (port 0) 6 (slot (arg 9)) cur lookup
    rw [show j.a n 6 = .nil from rfl,← zero,reg_saved] at step
    simpa [Store.put] using step
  have diff : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [cur,← reg_saved,zero];simp
  have checked := Routine.seq_runs (port 27) start (ifEq_false (P:=directRound side) diff run)
  have size := one.output_size
  have size' := two.output_size
  refine ⟨t,x,y,_,checked.mono le_rfl (by unfold Job.room;omega),
    ⟨tree,rfl,ok.zip,⟨lo,hi,vs,cl,pol⟩,shape,rep,l,r,fy,?_⟩,post.symm ▸ part,
    pos,keep.trans ptr,acc,nil.trans ((save _ (by decide : arg 9 ≠ arg 7)).trans load.nil),?_,?_⟩
  · intro row
    simpa only [Finmap.mem_insert] using fx
  · refine load.keep.trans (Preserved.trans ?_ fixed)
    intro k h
    exact save k (fun eq => by subst k; exact (by unfold Protected; decide : ¬Protected (arg 7)) h)
  have len : j.items.length = j.inner.length := by rw [← ok.zip];simp [ok.len]
  have fee : siteReserve x = rate_sp*phi + I_walk*j.items.length := by rw [len];rfl
  rw [fee,Job.items,Job.credit,Job.charge]
  omega

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
