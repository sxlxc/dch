module

public import DCH.Merger.Machine.ScanPivotNativeForwardSeparated
import Mathlib.Tactic

/-! For horizontally separated inputs, one native program supports every legal mixed history. No general-position or per-edit shape hypothesis is needed. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open History
open RimDelete (packetSize)
variable {S T : Finset Point} {jobs : List Request}

theorem Apart.allows (sep : Apart I g) (ok : I.Legal)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) : Allows I d p L := by
  intro gone left right cut
  have erased : p∉(target_).points := by
    rw [←side_union _ d,Solo.other_after]
    exact fun h => (Finset.mem_union.mp h).elim
      (fun e => Tie.erased ok legal gone (List.mem_toFinset.mp e))
      (fun e => away (List.mem_toFinset.mp e))
  have new_ : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice erased legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  have now : (target_).visible=left++editedEnds I target_ right++right.tail := by
    simp only [new_,editedEnds,List.append_assoc,split_first]
  by_cases same : g=d
  · subst g
    have no : ¬Gate I d left right := by
      rintro ⟨⟨b,low,own⟩,_⟩
      exact ((prev_iff cut).mp low).2.2.1.asymm (sep.lt legal.present own)
    rw [ite_eq_right no]
    exact (sep.keep legal).order now
  · obtain rfl : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    split
    · exact (sep.keep legal).order now
    · exact sep.outer legal cut now (by assumption)

theorem Apart.edits (sep : Apart I g) (ok : I.Legal)
    (legal : Zig.Legal D h I jobs) : Edits I jobs := by
  induction jobs generalizing I with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨head,tail⟩ := legal
    exact ⟨sep.allows ok head.edit head.away,ih (sep.keep head.edit) head.edit.result tail⟩

theorem fork_separated (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Legal D m.heap (inputsAt false S T) jobs)
    (sep : Apart (inputsAt false S T) g) :
    let I := inputsAt false S T
    let total := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir : ℕ) (out : List Cell) (c : Init.Primed m.heap n.heap D I dir out)
      (after : State) (time peak : ℕ),
      Init.fork.Runs m n (170*total+204) (m.size+3*total+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Executes D m.heap dir c.l c.r (initial c) jobs after time peak ∧
      after.Valid D m.heap dir c.l c.r ∧ after.input=final I jobs ∧
      170*total+204+time≤1239*(1+total+units I jobs) ∧
      170*total+204+time≤1800*total+204+2007*packetSize jobs ∧
      max (m.size+3*total+4) peak ≤ m.size+4*total+4+3*packetSize jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,out,run,root,hull,⟨c⟩,_⟩ := Init.fork_runs m lhs rhs a b leftReg rightReg
  have start_ : (initial c).Valid D m.heap dir c.l c.r :=
    start_session c (hull.points.trans (inputsAt_visible _ _ _).symm)
  obtain ⟨after,time,peak,path⟩ := sequence start_ legal (sep.edits c.ready.legal legal)
  obtain ⟨ok,eq,paid,cap,size⟩ := path.bounds
  have len : RimDelete.count (inputsAt false S T)≤A.length+B.length := by
    have al := congrArg List.length a.points
    have bl := congrArg List.length b.points
    rw [List.length_map] at al bl
    simp [RimDelete.count,inputsAt,←al,←bl]
  refine ⟨n,node,dir,out,c,after,time,peak,run,root,hull,path,ok,eq,?_,?_,?_,size⟩
  · change time≤1239*units (inputsAt false S T) jobs at paid
    omega
  · have result := cost path
    change time≤1630*RimDelete.count (inputsAt false S T)+2007*packetSize jobs at result
    omega
  · have bound := space path
    change peak+(inputsAt false S T).visible.length≤n.size+RimDelete.count (inputsAt false S T)+
      3*packetSize jobs at bound
    change peak≤n.size+volume (inputsAt false S T) jobs at cap
    have hs := run.output_size
    omega


end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
