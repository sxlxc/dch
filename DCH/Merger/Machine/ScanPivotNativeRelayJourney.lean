module

public import DCH.Merger.Machine.ScanPivotNativeRelayTotal
import Mathlib.Tactic

/-! First replacements may start anywhere. Each side may continue at the last right guard or its current predecessor, interleaving sides arbitrarily. No further same-side neighbor is required. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

open History
variable {a₀ : PositionPair} {before after : History.State} {jobs : List Request} {time peak : ℕ}

def Travel (a : PositionPair) (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Next I d p y ∧ (L=[] ∨ Swing.Eligible I d p L y) ∧
    (a d=.start ∨ a d=.vertex p ∨ a d=.vertex y)

theorem Travel.motion (step : Travel a₀ I d p L y) :
    Motion I d p L a₀ (Dual.set a₀ d y) := by
  obtain ⟨next,rule,from_⟩ := step
  have high := next
  obtain ⟨own,P,Q,cut⟩ := next
  have h : Swing.Eligible I d p L y := rule.elim
    (fun empty => ⟨own,P,Q,cut,Or.inl empty⟩) id
  constructor
  · rw [Dual.set_current]
    refine ⟨_,_,.keep,.inl (Passage.edit cut h ?_),.keep⟩
    rcases from_ with eq|eq|eq
    · rw [eq];exact Or.inl trivial
    · rw [eq];exact Or.inl rfl
    · exact Or.inr eq
  · rw [Dual.set_other]
    exact ⟨.keep,.inr ⟨_,high⟩⟩

def Journey : PositionPair → Inputs → List Request → Prop
  | _,_,[] => True
  | a,I,e::es => ∃y,Travel a I e.side e.point e.packet y ∧
      Journey (Dual.set a e.side y) (e.next I) es

def cold : PositionPair := fun _ => .start

theorem cold_valid : Live wallet cold := by intro d u h;cases h

theorem travel (path : Journey a₀ I jobs) : ∃b,Through a₀ I jobs b := by
  induction jobs generalizing a₀ I with
  | nil => exact ⟨a₀,rfl⟩
  | cons e es ih =>
    obtain ⟨y,go,next⟩ := path
    obtain ⟨b,body⟩ := ih next
    exact ⟨b,_,go.motion,body⟩

theorem journey (run : Executes D h dir l r before f wallet jobs after F new_ time peak j skipped)
    (path : Journey cold before.input jobs) :
    ∃b,Through cold before.input jobs b ∧ Live new_ b ∧ time+total after.input F new_ b≤
      total before.input f wallet cold+3326*units before.input jobs := by
  obtain ⟨b,go⟩ := travel path
  exact ⟨b,go,mixed run cold_valid go⟩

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
      (new_ : Wallet) (time peak j : ℕ) (skipped : List Point) (finalSpot : PositionPair),
      create.Runs m n (180*count_+257) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ registers n=book loc empty ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare empty jobs after F new_ time peak j skipped ∧
      Memo.Valid D m.heap dir u v after F ∧ Valid after.input new_ ∧ after.input=final I jobs ∧
      Live new_ finalSpot ∧
      180*count_+257+time+total after.input F new_ finalSpot≤3326*(1+count_+units I jobs) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,next,F,w,time,peak,j,skipped,
    go,root,hull,valid,bank,run,ok,held,equal,_,fee,space,size⟩ :=
    fork_mixed m lhs rhs a b leftReg rightReg legal
  obtain ⟨finalSpot,entry⟩ := travel path
  obtain ⟨live,bound⟩ := fee _ _ cold_valid entry
  exact ⟨n,node,dir,u,v,out,C,E,loc,next,F,w,time,peak,j,skipped,finalSpot,
    go,root,hull,valid,bank,run,ok,held,equal,live,bound,space,size⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
