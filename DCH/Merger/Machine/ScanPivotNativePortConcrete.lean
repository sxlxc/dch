module

public import DCH.Merger.Machine.ScanPivotNativePortImage
import Mathlib.Tactic

/-! A complete invocation for one finite representation. Both PM routines and the certificate updates share the same input, output, internal clocks, books and locator fields. -/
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

variable {X Y : Finset Point} {base end_ : ExtractorMove.Mem}
  {node : ℕ} {cells_ : List Cell} {n_ : ℕ}

open Filter
local notation "arena_" => (Ultrafilter.toFilter (Symbolic.Scale.filter Symbolic.Online.scale))

variable {id : ℕ} {q₀ q₁ : Image c} {nextName : Point → ℕ}

def requestTime (n report raw added work : ℕ) :=
  raw+added+work+240+126*n+94*report

def requestPeak (s : Local) (q₀ q₁ : Image c) (n report raw added work : ℕ) :=
  s.size+(raw+added+occupied q₀+64*work)+3*occupied q₀+3*occupied q₁+240+126*n+94*report

structure Concrete (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : State) (q₀ : Image c) (name : Point → ℕ) (e : Request)
    (after : State) (q₁ : Image c) (nextName : Point → ℕ)
    (s t : Local) (i ticks high : ℕ) : Prop where
  prior : Config D h dir l r before q₀ name
  legal : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  trace : ∃(u : Local) (raw : CallResult (Symbolic.Concrete c)) (added work : ℕ),
    (Init.openSlot.code 0).Runs s u 7 s.size ∧
    (Comparison.equal 2 3).target u=some e.side ∧
    ReadPacket u.heap (u.reg 1) e.packet (18*e.packet.length+2) ∧
    Books.Tracked c q₀.manager q₀.records e.side (name e.point) e.packet raw added q₁.records work ∧
    raw.state=q₁.manager ∧ raw.output=(e.output before.input).map nextName ∧
    Signals q₀ q₁ u e.side (name e.point) e.packet raw.output t ∧
    ticks=requestTime e.packet.length raw.output.length raw.time added work ∧
    high=requestPeak s q₀ q₁ e.packet.length raw.output.length raw.peak added work
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point
    e.packet after.a after.b after.loc
  issued : ∃reg es,Ready ⟨reg,s.heap⟩ before.input dir l r before.a before.b es ∧
    OutputOwned s t dir l r before.a before.b es
  output : t.heap=after.heap
  update : after.input=e.next before.input
  next : Config D h dir l r after q₁ nextName
  elapsed : ticks+phi q₁≤phi q₀+rate_*e.units before.input
  memory : high≤before.heap.keys.card+cap_*(1+RimDelete.count before.input+e.packet.length)

theorem Invoked.concrete (call : Invoked D h dir l r before bank book e ans links after s t i)
    (a : c∈bank.paper.base.support) (b : c∈ans.state.base.support)
    (old : phi (image bank c a)=Books.potential bank.paper)
    (renew : phi (image ⟨ans.state,links⟩ c b)=Books.potential ans.state) :
    Concrete D h dir l r before (image bank c a) book.locate e after
      (image ⟨ans.state,links⟩ c b)
      (Tie.Book.extend bank.paper.base.serial book.locate (e.output before.input))
      s t i (clock e.packet.length ans) (peak s bank e.packet.length ans) := by
  refine ⟨config call.old call.prior a,call.eligible,call.entry,call.slot,call.packet,call.input,
    ?_,call.changed,call.issued,call.output,call.update,config call.valid call.next b,?_,call.space⟩
  · obtain ⟨_,raw,added,k,exec,same,order,time_,peak_,_,_⟩ :=
      Books.project_update call.prior.ready call.eligible.edit call.manager b
    obtain ⟨u,go,test,run⟩ := call.execution.action
    have emitted := (Books.replace_correct call.prior.ready call.eligible.edit call.manager).2.1
    refine ⟨u,raw,added,k,go,test,run.packet,exec,same,order.trans emitted,?_,?_,?_⟩
    · rw [order];exact run.stages.project a b
    · rw [clock,←time_,requestTime,order]
    · rw [peak,requestPeak,occupied_eq,occupied_eq,order]
      change _=s.size+(raw.peak+added+25*bank.paper.base.volume+64*k)+
        3*Books.ops.space bank.paper+3*Books.ops.space ans.state+240+126*e.packet.length+
        94*ans.output.length
      rw [peak_]
  · rw [old,renew];exact call.time
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
