module

public import DCH.Merger.Machine.ScanPivotNativeDualTravel
import Mathlib.Tactic

/-! Recognize simultaneous runs from source positions and input edits alone, with unrestricted changes of side and no supplied contact table. -/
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

namespace Zig.Dual
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open History

def Journey : PositionPair → Inputs → List Request → Prop
  | _,_,[] => True
  | a,I,e::es => ∃y,Travel a I e.side e.point e.packet y ∧
      Journey (set a e.side y) (e.next I) es

def cold : PositionPair := fun _ => .start

theorem cold_valid : Valid I cold := by intro d u h;cases h

variable {a₀ : PositionPair} {before after : History.State} {jobs : List Request} {time peak : ℕ}

theorem travel (path : Journey a₀ I jobs) (start_ : Valid I a₀) (legal : Zig.Legal D h I jobs) :
    ∃b,Through a₀ I jobs b := by
  induction jobs generalizing a₀ I with
  | nil => exact ⟨a₀,rfl⟩
  | cons e es ih =>
    obtain ⟨y,go,next⟩ := path
    obtain ⟨entry,rest⟩ := legal
    obtain ⟨b,body⟩ := ih next (start_.after entry.edit entry.away go.1 go.2.1) rest
    exact ⟨b,_,go.motion start_,body⟩

theorem journey (run : Anchor.Executes D h dir l r before f jobs after F time peak j skipped)
    (path : Journey cold before.input jobs) (legal : Zig.Legal D h before.input jobs) :
    ∃b,Through cold before.input jobs b ∧ time+Anchor.total after.input F b≤
      Anchor.total before.input f cold+3221*units before.input jobs := by
  obtain ⟨b,go⟩ := travel path cold_valid legal
  exact ⟨b,go,mixed run go⟩

variable {S T : Finset Point}

theorem fork_journey (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Zig.Legal D m.heap (inputsAt false S T) jobs)
    (path : Journey cold (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (after : History.State) (F : Mate)
      (time peak j : ℕ) (skipped : List Point) (finalSpot : PositionPair),
      create.Runs m n (180*count_+246) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      Anchor.Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare jobs after F time peak j skipped ∧
      Memo.Valid D m.heap dir u v after F ∧ after.input=final I jobs ∧
      180*count_+246+time+Anchor.total after.input F finalSpot≤3221*(1+count_+units I jobs) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,next,F,time,peak,j,skipped,
    go,root,hull,valid,run,ok,equal,_,fee,space,size⟩ :=
    fork_billed m lhs rhs a b leftReg rightReg legal
  obtain ⟨finalSpot,entry⟩ := travel path cold_valid legal
  exact ⟨n,node,dir,u,v,out,C,E,loc,next,F,time,peak,j,skipped,finalSpot,
    go,root,hull,valid,run,ok,equal,fee _ _ entry,space,size⟩

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
