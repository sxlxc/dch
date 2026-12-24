module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionStep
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
namespace Fusion

def top (xs : List SiteData) (w : Word) := (xs.getLast?.map (Word.ptr ∘ SiteData.addr)).getD w

theorem top_cons (x : SiteData) (xs : List SiteData) (w : Word) :
    top (x::xs) w = top xs (.ptr x.addr) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    unfold top
    simp [List.getLast?_cons]

inductive Made (side : Bool) : Heap → Word → Word → List Job → Heap → List SiteData → List SiteData → Prop
  | nil {f a b} : Made side f a b [] f [] []
  | cons {f a b j js x y g xs ys} (result : Result side j x y f)
      (more : Made side (layer f j x y a b) (.ptr x.addr) (.ptr y.addr) js g xs ys) :
      Made side f a b (j::js) g (x::xs) (y::ys)

def loop (side : Bool) : Machine := repeatWhileNeq (port 0) (slot (arg 9)) (port 27) (round side)
def space (js : List Job) := (js.map Job.room).sum
def charges (js : List Job) := (js.map fun j => j.charge + 2).sum
def credit (js : List Job) := (js.map Job.credit).sum

variable {s : State} {h f : Heap} {js : List Job} {w : Word}

theorem loop_runs (side : Bool) (tape : Tape h w js) (part : Split s.heap h f) (cur : s.reg (port 0) = w)
    (zero : saved s (arg 9) = .nil) (paths : ∀ j ∈ js, Job.ready j f) :
    ∃ t xs ys k, (loop side).Runs s t k (s.size + space js) ∧
      Made side f (saved s (cell 24)) (s.reg (port 1)) js t.heap xs ys ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = top ys (s.reg (port 1)) ∧
      saved t (cell 24) = top xs (saved s (cell 24)) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ k + archiveReserve xs + archiveReserve ys ≤ credit js + charges js + 1 := by
  induction tape generalizing s f with
  | nil =>
    have hp : s.heap = f := by rw [part.eq,Finmap.empty_union]
    exact ⟨s,[],[],1,whileNeq_done (cur.trans zero.symm),by rw [hp];exact .nil,
      cur,rfl,rfl,zero,fun _ _ => rfl,le_rfl⟩
  | @cons g u v w js i n j _ ok pkt sp fi fn ih =>
    obtain ⟨t,x,y,k,go,out,rest,pos,head,acc,nil,keep,cost⟩ :=
      round_runs side zero cur part fi fn ok pkt sp (paths j List.mem_cons_self)
    obtain ⟨r,xs,ys,m,run,done_,stop,rev,forward,z,kept,paid⟩ := ih (swapSplit rest) pos
      (nil.trans zero) (fun a h => Segment.mono (paths a (.tail j h)) out.contains)
    have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by
      change _ ≠ saved s _
      rw [zero,cur];simp
    have size := go.output_size
    have peak : space (j::js) = j.room + space js := rfl
    rw [head,acc] at done_
    rw [head] at rev
    rw [acc] at forward
    refine ⟨r,x::xs,y::ys,_,(whileNeq_step ne go run).mono le_rfl (by rw [peak];omega),
      .cons out done_,stop,by rw [top_cons,rev],by rw [top_cons,forward],z,keep.trans kept,?_⟩
    change k + 2 + m + (siteReserve x + archiveReserve xs) + (siteReserve y + archiveReserve ys)
      ≤ j.credit + credit js + (j.charge + 2 + charges js) + 1
    omega

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
