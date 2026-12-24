module

public import DCH.Merger.Machine.ScanPivotNativePortBudget
import Mathlib.Tactic

/-! Every call starts from the exact state left by its predecessor. Projecting the same history to any surviving finite interpretation realizes all of its actual two-phase runs. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


open History
open RimDelete (packetSize count_delta report_delta visible_count)
variable {links : Table ans.state} {before after : State} {e : Request}
local notation "total_" => RimDelete.count I
local notation "input_" => RimDelete.count before.input

local notation "rate_" => revised Books.rate
local notation "cap_" => enlarge Books.rate
variable {last : Store} {nextBook : LocatorTable} {jobs : List Request}
  {time high : ℕ} {calls : List (CallResult ResidentState)}

def request (e : Request) : Extended.Request := ⟨e.side,e.point,e.packet⟩

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → Store → LocatorTable → List Request → State → Store → LocatorTable →
    List (CallResult ResidentState) → ℕ → ℕ → Prop
  | nil {s : State} {bank : Store} {book : LocatorTable}
      (valid : s.Valid D h dir l r) (prior : Good bank s.input s.loc book) :
      Executes D h dir l r s bank book [] s bank book [] 0
        (s.heap.keys.card+3*Books.ops.space bank.paper)
  | cons {s u t : State} {e : Request} {es : List Request} {a b : Local} {i time high : ℕ}
      {bank last : Store} {book nextBook : LocatorTable} {ans : CallResult ResidentState}
      {links : Table ans.state} {calls : List (CallResult ResidentState)}
      (head : Invoked D h dir l r s bank book e ans links u a b i)
      (tail : Executes D h dir l r u ⟨ans.state,links⟩
        (Symbolic.successor bank.paper.base book s.input (e.next s.input) ans.state.base)
        es t last nextBook calls time high) :
      Executes D h dir l r s bank book (e::es) t last nextBook (ans::calls)
        (clock e.packet.length ans+time) (max (peak a bank e.packet.length ans) high)

theorem sequence (start_ : before.Valid D h dir l r)
    (prior : Good bank before.input before.loc book) (legal : Zig.Legal D h before.input jobs) :
    ∃after last nextBook calls time high,
      Executes D h dir l r before bank book jobs after last nextBook calls time high := by
  induction jobs generalizing before bank book with
  | nil => exact ⟨_,_,_,_,_,_,.nil start_ prior⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_ _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨ans,manager⟩ := Books.replace_total prior.ready legal.edit
    obtain ⟨links,u,t,head⟩ := invoke (s:=s) start_ prior legal slot rfl rfl rfl manager
    obtain ⟨_,_,_,_,_,_,run⟩ := ih head.valid head.next (head.update ▸ tail)
    exact ⟨_,_,_,_,_,_,.cons head run⟩

theorem Executes.record
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    Books.History before.input bank.paper book (jobs.map request) calls last.paper nextBook := by
  induction run with
  | nil _ prior => exact .nil prior.ready
  | cons head _ ih =>
    rw [head.update] at ih
    exact .cons head.prior.ready head.eligible.edit head.manager ih

theorem Executes.project
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high)
    (n : c∈last.paper.base.support) :
    ∃m,Books.Realized c bank.paper m (jobs.map request) calls last.paper n :=
  run.record.project n

theorem Executes.terminal
    (run : Executes D h dir l r before bank book jobs after last nextBook calls time high) :
    after.Valid D h dir l r ∧ Good last after.input after.loc nextBook ∧
    after.input=final before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok prior => exact ⟨ok,prior,rfl,by simp [volume]⟩
  | @cons s u t e es a b i time high bank last book nextBook ans links calls head _ ih =>
    obtain ⟨valid,prior,eq,size⟩ := ih
    rw [head.update] at eq size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    exact ⟨valid,prior,eq,by rw [volume,List.length_cons];omega⟩
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
