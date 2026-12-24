module

public import DCH.Merger.Machine.ScanPivotNativeHostTied
import Mathlib.Tactic

/-! The finite repeat loop terminates by comparison with the compact successor. It has no length counter or coded packet cursor supplied by the caller. -/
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
variable {name : Point → ℕ} {stop head_ : ℕ}

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

structure Tape (h : Storage) (f : File) (arc : List Point) (endA endB : Word) : Prop where
  active : SourceSplice.Links h 1 (arc.map f.local_) endA
  peer : SourceSplice.Links h 1 (arc.map f.coded) endB
  rows : ∀q∈arc,Row f h q
  away : ∀q∈arc,Word.ptr (f.local_ q)≠endA
  separate : ∀q∈arc,∀x∈arc,f.local_ q≠f.base x ∧ f.coded q≠f.base x
  left : (arc.map f.base).Nodup
  right : (arc.map f.user).Nodup

theorem Tape.next (a : Tape h f (q::arc) endA endB) (e : Tied h k f [q]) :
    Tape k f arc endA endB := by
  have same (i : ℕ) : FingerTree.Code.read k i 1=FingerTree.Code.read h i 1 :=
    e.frame _ _ (.inl (by decide)) (.inl (by decide))
  refine ⟨a.active.2.copy (fun _ _ => same _),a.peer.2.copy (fun _ _ => same _),
    ?_,fun _ m => a.away _ (.tail _ m),fun _ m _ n => a.separate _ (.tail _ m) _ (.tail _ n),
    (List.nodup_cons.mp a.left).2,(List.nodup_cons.mp a.right).2⟩
  intro x hx
  have row := a.rows x (.tail _ hx)
  obtain ⟨u,v⟩ := a.separate _ (.tail _ hx) _ List.mem_cons_self
  refine ⟨(e.frame _ _ (.inr (by simpa using u)) (.inl (by decide))).trans row.local_,
    (e.frame _ _ (.inr (by simpa using v)) (.inl (by decide))).trans row.coded,
    (e.frame _ _ (.inl (by decide)) (.inl (by decide))).trans row.base,
    e.keys ▸ row.base_live,e.keys ▸ row.handle_live⟩

def serial : Routine 10 9 := .repeatUntil (.equal 7 8) 0 (step.code 0)

theorem serial_runs (input : Tape s.heap f arc endA endB)
    (here : s.reg 7=nextAt (arc.map f.local_) endA)
    (there : s.reg 6=nextAt (arc.map f.coded) endB)
    (last : s.reg 8=endA) :
    ∃t,serial.Runs s t (16*arc.length+1) s.size ∧ Tied s.heap t.heap f arc ∧ fixed s t := by
  induction arc generalizing s with
  | nil =>
    have test : (Comparison.equal 7 8).target s=some true := by simp [Comparison.target,here,last,nextAt]
    exact ⟨s,Routine.until_done test,⟨rfl,by intros;rfl,by simp,by simp [Back]⟩,fun _ _ => rfl⟩
  | cons q arc ih =>
    have test : (Comparison.equal 7 8).target s=some false := by
      simp [Comparison.target,here,last,nextAt,input.away q List.mem_cons_self]
    have row := input.rows _ List.mem_cons_self
    obtain ⟨a,act,eq,left,right,frame⟩ := step_exec row here there input.active.1 input.peer.1
    have tied : Tied s.heap a.heap f [q] := by rw [eq];exact .one row
    obtain ⟨t,done_,tail,rest⟩ := ih (s:=a) (input.next tied) left right ((frame _ (by decide)).trans last)
    have go := Routine.until_step test (step.sound 0 act).1 done_
    have size : a.size=s.size := congrArg Finset.card tied.keys
    refine ⟨t,go.mono ?_ (by simp [size]),
      tied.cons tail (List.nodup_cons.mp input.left).1 (List.nodup_cons.mp input.right).1,
      fun j hj => (rest j hj).trans (frame j hj)⟩
    have cost : step.cost≤14 := by decide
    rw [List.length_cons];omega

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
