module

public import DCH.Merger.Machine.ScanPivotNativeExtract
import Mathlib.Tactic

/-! Repair both boundary records after the tangent walk with a finite right guard. Every read and store uses a register in the same ten-register file. -/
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

namespace Tangent
variable {b : Point} {g : Bool}

def boot : Small := .seq (assign (.copy 5 1)) (assign (.clear 7))
def bounded : Routine 10 9 :=
  .seq 0 (boot.code 0) (.seq 0 walk (.seq 0 extract Mark.connect))
def boundedCost (n : ℕ) := boot.cost+1+(walkCost n+1+(extractCost+1+Mark.connectCost))

theorem bounded_runs (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++arc++b::right) (src : b∈J.side g) (one : ∀q∈arc,q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 4=Publish.encode loc left.getLast?)
    (stop_ : w.regs 5=.ptr (loc b)) :
    ∃t,bounded.Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (boundedCost arc.length) w.heap.keys.card ∧
      Mark.Linked w t J loc left arc (b::right) := by
  let s : Local := ⟨w.regs,w.heap⟩
  let a := (s.put 1 (s.reg 5)).put 7 .nil
  have initial := (boot.sound 0 (s:=s) (t:=a) rfl).1
  have keep : Frame s a := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨u,go,f,entry⟩ := walk_runs (s:=a) st rfl dis cut src one nil_ stop_ base rfl
  have fr := keep.trans f
  obtain ⟨v,get,g,lo,head_,last_⟩ := extract_runs (s:=u) st f.heap dis cut src one
    ((fr.preserved 0 (by decide)).trans nil_) entry
    ((fr.preserved 4 (by decide)).trans base) ((fr.preserved 5 (by decide)).trans stop_)
  have ok := fr.trans g
  obtain ⟨t,run,out⟩ := Mark.connect_runs (s:=v) st cut ok.heap ok.preserved
    (lo.trans ((fr.preserved 4 (by decide)).trans base)) ((ok.preserved 5 (by decide)).trans stop_)
    head_ last_ ((ok.preserved 0 (by decide)).trans nil_)
  refine ⟨t,(Routine.seq_runs 0 initial (Routine.seq_runs 0 go (Routine.seq_runs 0 get run))).mono
    le_rfl ?_,out⟩
  change max s.size (max a.size (max u.size v.size))≤s.size
  rw [ok.size,fr.size,keep.size];simp

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
