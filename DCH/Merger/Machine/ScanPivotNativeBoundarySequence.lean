module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryMaximum
import Mathlib.Tactic

/-! Automatic coverage of histories with arbitrary side alternation at exposed endpoints, retaining the ability to resume interior replacements. -/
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

namespace Zig.Boundary
open March Memo Trim Glide Region Anchor Relay Handoff
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open History
variable {a₀ a₁ : Marks} {before after : History.State} {jobs : List Request} {time peak : ℕ}

def Ends : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Maximal I e.side e.point e.packet ∧ Ends (e.next I) es

def Edges : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Edge I e.side e.point e.packet ∧ Edges (e.next I) es

theorem paid (run : Handoff.Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Edges before.input jobs) :
    k=0 ∧ j=0 ∧ skipped=[] ∧ time≤4009*units before.input jobs := by
  suffices k=0 ∧ j=0 ∧ skipped=[] by
    obtain ⟨rfl,rfl,rfl⟩ := this
    exact ⟨rfl,rfl,rfl,by simpa using run.bounds.2.2.2.1⟩
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨rfl,rfl,rfl⟩ := free head.receipt head.eligible.edit high
    obtain ⟨rfl,rfl,rfl⟩ := ih (head.update ▸ rest)
    exact ⟨rfl,rfl,rfl⟩

theorem admissible (run : Handoff.Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Ends before.input jobs) (live : Live a₀) :
    Edges before.input jobs ∧ ∃a₁,Through a₀ before.input jobs a₁ ∧ Live a₁ := by
  induction run generalizing a₀ with
  | nil => exact ⟨trivial,_,rfl,live⟩
  | cons head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨mid,open_,next⟩ := high.move head.eligible.edit live
    obtain ⟨steps,final_,loop,stable⟩ := ih (head.update ▸ rest) next
    exact ⟨⟨high.at_edge head.eligible.edit,head.update ▸ steps⟩,_,⟨mid,open_,head.update ▸ loop⟩,stable⟩

theorem endpoints (run : Handoff.Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Ends before.input jobs) (live : Live a₀) (held : Match wallet a₀) :
    k=0 ∧ j=0 ∧ skipped=[] ∧ time≤4009*units before.input jobs ∧
      ∃a₁,Through a₀ before.input jobs a₁ ∧ Live a₁ ∧ Match new_ a₁ ∧
        time+total after.input F new_ a₁≤total before.input f wallet a₀+
          5769*units before.input jobs := by
  obtain ⟨edges,b,steps,valid⟩ := admissible run path live
  obtain ⟨x,y,z,cost⟩ := paid run edges
  exact ⟨x,y,z,cost,b,steps,valid,mixed run held steps⟩

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
