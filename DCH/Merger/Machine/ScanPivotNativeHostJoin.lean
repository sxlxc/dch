module

public import DCH.Merger.Machine.ScanPivotNativeHostWalk
import Mathlib.Tactic

/-! A single ten-register routine installs both directions of the publication links and every changed bridge, regardless of the number of switches. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {name : Point → ℕ} {stop : ℕ}

def stash : Small := assign (.copy 6 8)
def open_ : Small := .seq (assign (.copy 4 1)) (assign (.copy 8 6))

def run : Routine 10 9 :=
  .seq 0 (stash.code 0) (.seq 0 stamp (.seq 0 (open_.code 0) (.seq 0 walk finish)))

theorem execute (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (end_ : w.regs 7=.ptr stop) (slot : w.regs 6=nextAt ((fresh_).map name) (.ptr stop))
    (stream : Stream w.heap name loc stop fresh_) :
    ∃k m,run.Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ (35*(fresh_).length+30) w.heap.keys.card ∧
      Stamped w.heap k target_ name loc fresh_ ∧ Repaired ⟨w.regs,k⟩ m target_ loc := by
  let s : Local := ⟨w.regs,w.heap⟩
  let a := s.put 8 (s.reg 6)
  have start_ := (stash.sound 0 (s:=s) (t:=a) rfl).1
  have vis (q : Point) (hq : q∈fresh_) : q∈(target_).visible := (List.mem_filter.mp hq).1
  have live (q : Point) (hq : q∈fresh_) : loc q∈a.heap.keys :=
    Retained.read_live (snap.staged.refs _ (snap.staged.mem_visible (vis _ hq))).2.2.1
  have hit (q : Point) (hq : q∈fresh_) : q∈(target_).points :=
    upperVertices_subset _ (mem_upperChain.mp (vis q hq))
  have nd : ((fresh_).map loc).Nodup :=
    ((Tie.Book.nodup target_).filter _).map_on fun _ hq _ hr =>
      snap.staged.unique _ (snap.staged.mem_visible (vis _ hq)) _ (snap.staged.mem_visible (vis _ hr))
  obtain ⟨b,first,tagged,frame⟩ := stamp_runs (s:=a) live hit nd stream end_ slot
  let c := (b.put 1 (b.reg 4)).put 6 (b.reg 8)
  have ready := tagged.writes.snapshot snap
  have body := (open_.sound 0 (s:=b) (t:=c) rfl).1
  have low : c.reg 1=Publish.encode loc left.getLast? := (frame 4 (by decide)).trans snap.lo
  have high : c.reg 5=Publish.encode loc right.head? := (frame 5 (by decide)).trans snap.hi
  have zero : c.reg 0=.nil := (frame 0 (by decide)).trans snap.nil_
  have cursor : c.reg 6=nextAt ((fresh_).map name) (.ptr stop) := (frame 8 (by decide)).trans slot
  have current : Stream c.heap name loc stop fresh_ := stream.frame (fun i f hf =>
    tagged.writes.frame i f (by fin_cases f <;> first | decide | simp at hf))
  obtain ⟨v,t,act,last,wire,saved_⟩ := walk_runs (s:=c) ready.staged rfl snap.now zero low high ((frame 7 (by decide)).trans end_) cursor current
  have go := Routine.seq_runs 0 start_ (Routine.seq_runs 0 first
    (Routine.seq_runs 0 body (Routine.seq_runs 0 act last)))
  have sz : b.size=a.size := congrArg Finset.card tagged.writes.size
  have cost : stash.cost+open_.cost≤6 := by decide
  refine ⟨b.heap,⟨t.reg,t.heap⟩,go.mono (by omega) ?_,tagged,
    Mark.final_wiring ready legal missing dis wire.keys ?_ wire.frame wire.hit⟩
  · have eq : c.size=b.size := rfl
    rw [eq,sz]
    change max s.size (max s.size (max s.size (max s.size s.size)))≤s.size
    simp
  · intro j hj
    change t.reg j=w.regs j
    rw [saved_ j (by simp at hj ⊢;tauto)]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact frame 0 (by decide)
    · exact frame 4 (by decide)
    · exact frame 5 (by decide)
    · exact frame 9 (by decide)
end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
