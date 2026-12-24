module

public import DCH.Merger.Machine.ScanPivotNativeHostLookup
import Mathlib.Tactic

/-! One finite repeat-until loop installs all reverse links on the reported compact handles. It touches no field of a surviving handle outside the report. -/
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

def stamp : Routine 10 9 := .repeatUntil (.equal 6 7) 0 (backlink.code 0)

def Back (h : Storage) (name loc : Point → ℕ) (arc : List Point) :=
  ∀x∈arc,FingerTree.Code.read h (loc x) 7=some (.ptr (name x))

structure Stamped (h k : Storage) (J : Inputs) (name loc : Point → ℕ)
    (arc : List Point) : Prop where
  writes : Memo.Writes h k J loc
  off : ∀i,i∉arc.map loc → FingerTree.Code.read k i 7=FingerTree.Code.read h i 7
  set : Back k name loc arc

theorem stamp_runs
    (live : ∀x∈arc,loc x∈s.heap.keys)
    (hit : ∀x∈arc,x∈J.points)
    (nd : (arc.map loc).Nodup)
    (stream : Stream s.heap name loc stop arc)
    (end_ : s.reg 7=.ptr stop) (slot : s.reg 6=nextAt (arc.map name) (.ptr stop)) :
    ∃t,stamp.Runs s t (12*arc.length+1) s.size ∧ Stamped s.heap t.heap J name loc arc ∧
      ∀a : Fin 10,a∈[0,4,5,7,8,9] → t.reg a=s.reg a := by
  induction arc generalizing s with
  | nil =>
    have done_ : (Comparison.equal 6 7).target s=some true := by simp [Comparison.target,end_,slot,nextAt]
    exact ⟨s,Routine.until_done done_,⟨.refl _,fun _ _ => rfl,by simp [Back]⟩,fun _ _ => rfl⟩
  | cons x arc ih =>
    obtain ⟨neq,pair,hop,tail⟩ := stream
    have row := live x List.mem_cons_self
    have go : (Comparison.equal 6 7).target s=some false := by simp [Comparison.target,end_,slot,nextAt,neq]
    obtain ⟨b,act,eq,pos,frame⟩ := backlink_exec pair slot row hop
    have writes : Memo.Writes s.heap b.heap J loc := by rw [eq];exact .field row (hit _ List.mem_cons_self)
    obtain ⟨ne,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨t,rest,paid,saved⟩ := ih (s:=b) (fun _ m => writes.size ▸ live _ (.tail _ m))
      (fun _ m => hit _ (.tail _ m)) unique
      (tail.frame (fun a f hf => writes.frame a f (by fin_cases f <;> first | decide | simp at hf)))
      ((frame _ (by decide)).trans end_) pos
    have run := Routine.until_step go (backlink.sound 0 act).1 rest
    have size : b.size=s.size := congrArg Finset.card writes.size
    refine ⟨t,run.mono ?_ (by simp [size]),⟨writes.trans paid.writes,?_,?_⟩,
      fun a ha => (saved a ha).trans (frame a ha)⟩
    · have fee : backlink.cost≤10 := by decide
      rw [List.length_cons];omega
    · intro i no
      rw [List.map_cons,List.mem_cons,not_or] at no
      rw [paid.off _ no.2,eq]
      simp [set_read row,no.1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · rw [paid.off _ ne,eq];simp [set_read row]
      exact paid.set _ m
end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
