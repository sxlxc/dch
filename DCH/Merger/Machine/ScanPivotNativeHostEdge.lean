module

public import DCH.Merger.Machine.ScanPivotNativeHostReverse
import Mathlib.Tactic

/-! Consume a coded name, advance its physical reply cursor, and perform the native ownership test and incoming-edge write for that vertex. -/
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

variable {name : Point → ℕ}
def saved (s t : Local) := ∀j : Fin 10,j∈[0,4,5,7,9] → t.reg j=s.reg j

theorem mark (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++right) (zero : s.reg 0=.nil)
    (cur : s.reg 2=Publish.encode loc left.getLast?)
    (high : s.reg 1=Publish.encode loc right.head?) :
    ∃t,Mark.write.Runs s t Mark.edge.cost s.size ∧
      Wired w.heap t.heap J loc right.head?.toList ∧
      saved s t ∧ t.reg 1=s.reg 1 ∧ t.reg 6=s.reg 6 := by
  have before q (hq : q∈left.getLast?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
  have after q (hq : q∈right.head?) : q∈J.visible :=
    cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)
  obtain ⟨t,act,frame⟩ := Mark.write_runs (s:=s)
    (by rw [heap];exact Mark.members st)
    before after zero (by exact high) cur
  refine ⟨t,act,⟨frame.size.trans (congrArg _ heap),?_,?_⟩,?_,frame.regs 1 (by decide),frame.regs 6 (by decide)⟩
  · intro i f constraint
    refine (frame.frame i f (constraint.imp_right ?_)).trans
      (congrArg (fun a => FingerTree.Code.read a i f) heap)
    intro off hit
    obtain ⟨q,m,rfl⟩ := Option.mem_map.mp hit
    exact off (List.mem_map_of_mem (Option.mem_toList.mpr m))
  · intro q hq
    exact Mark.at_guard cut frame.hit _ (Option.mem_toList.mp hq)
  · intro j hj
    exact frame.regs j (by rintro rfl;exact (by decide : (3 : Fin 10)∉[0,4,5,7,9]) hj)

def readNext : Small := .seq (assign (.copy 1 2)) (.seq fetch (load 6 6 6))

def round : Routine 10 9 := .seq 0 (readNext.code 0) Mark.write

def walk : Routine 10 9 := .repeatUntil (.equal 6 7) 0 round

def guard : Small := .seq (assign (.copy 1 2)) (assign (.copy 5 1))

def finish : Routine 10 9 := .seq 0 (guard.code 0) Mark.write

theorem readNext_exec (pair : Pair s.heap j i) (cur : s.reg 6=.ptr j)
    {value : Word} (hop : FingerTree.Code.read s.heap j 6=some value) :
    readNext.exec s=some ((next s (.ptr i)).put 6 value) := by
  let u := s.put 2 (s.reg 1)
  have copy : (assign (.copy 1 2) : Small).exec s=some u := rfl
  have fields : fetch.exec u=some (u.put 1 (.ptr i)) := fetch_exec (s:=u) pair cur
  have advance : (load 6 6 6).exec (u.put 1 (.ptr i))=some ((u.put 1 (.ptr i)).put 6 value) :=
    load_exec (s:=u.put 1 (.ptr i)) cur hop
  simp only [readNext,Script.exec,copy,Option.bind_some,fields,advance]
  rfl

theorem round_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++x::right) (zero : s.reg 0=.nil)
    (cur : s.reg 1=Publish.encode loc left.getLast?) (slot : s.reg 6=.ptr j)
    (pair : Pair s.heap j (loc x))
    {value : Word} (hop : FingerTree.Code.read s.heap j 6=some value) :
    ∃t,round.Runs s t 21 s.size ∧ Wired w.heap t.heap J loc [x] ∧ saved s t ∧
      t.reg 1=.ptr (loc x) ∧ t.reg 6=value := by
  let b := (next s (.ptr (loc x))).put 6 value
  have enter := readNext.sound 0 (readNext_exec pair slot hop)
  obtain ⟨t,act,wire,reg,here,passed⟩ := mark (s:=b) st heap cut zero cur rfl
  have walk_ := Routine.seq_runs 0 enter.1 act
  refine ⟨t,walk_.mono (by decide) (by simp [show b.size=s.size from rfl]),
    wire,?_,here,passed⟩
  intro a ha
  rw [reg a ha]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem finish_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++right) (zero : s.reg 0=.nil)
    (cur : s.reg 1=Publish.encode loc left.getLast?)
    (high : s.reg 5=Publish.encode loc right.head?) :
    ∃t,finish.Runs s t 17 s.size ∧ Wired w.heap t.heap J loc right.head?.toList ∧ saved s t := by
  let b := next s (s.reg 5)
  have enter := (guard.sound 0 (s:=s) (t:=b) rfl).1
  obtain ⟨t,act,wire,reg,_,_⟩ := mark (s:=b) st heap cut zero cur high
  have size : b.size=s.size := rfl
  exact ⟨t,(Routine.seq_runs 0 enter act).mono (by decide) (by simp [size]),wire,by
    intro a ha
    rw [reg a ha]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> rfl⟩
end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
