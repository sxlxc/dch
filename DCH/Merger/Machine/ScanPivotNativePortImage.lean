module

public import DCH.Merger.Machine.ScanPivotNativePortMixed
import Mathlib.Tactic

/-! A concrete interpretation stores just one manager, its splitter books and the two directional fields. All credits, including the search reserve, are computed from those data. -/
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

structure Image (c : Specialized.Setting) where
  manager : Labelled.Manager c.inner
  records : Books.Inventory
  channels : Links

def image (bank : Store) (c : Specialized.Setting) (m : c∈bank.paper.base.support) : Image c :=
  ⟨bank.paper.base.view c m,bank.paper.books c m,bank.fields c m⟩

def phi (q : Image c) :=
  q.manager.phi+Books.meter.extra c q.manager+Books.energy q.manager.core.raw q.records

def occupied (q : Image c) := 25*q.manager.size

structure Config (D : Physical.Directory) (h : Storage) (dir l r : ℕ) (state : State)
    (view : Image c) (name : Point → ℕ) : Prop where
  local_ : state.Valid D h dir l r
  fits : state.input.points⊆c.domain
  exclusive : exclusive state.input
  payload : Bound c view.manager state.input name state.loc view.channels
  books : Books.Own view.manager.core.raw view.records
  resident : view.manager.size + (Books.live view.manager.core.raw view.records -
    view.manager.core.raw.store.size) ≤ occupied view
  pointers : RimDelete.count state.input+state.input.visible.length≤2*occupied view
  live : occupied view≤Books.rate*(1+state.input.left.length+state.input.right.length)

theorem occupied_eq (m : c∈bank.paper.base.support) :
    occupied (image bank c m)=Books.ops.space bank.paper :=
  congrArg (25*·) (bank.paper.base.uniform c m).2.1

theorem credits (bank : Store) :
    ∀ᶠ c in arena_, ∃m : c∈bank.paper.base.support,phi (image bank c m)=Books.potential bank.paper := by
  filter_upwards [Symbolic.Uniform.extra_eq Books.meter bank.paper.base] with c val
  obtain ⟨m,paid⟩ := val
  refine ⟨m,?_⟩
  simp only [phi,image,Books.potential,Symbolic.Uniform.potential,
    (bank.paper.base.uniform c m).1,paid,bank.paper.same c m]

theorem config (valid : before.Valid D h dir l r) (prior : Good bank before.input before.loc book)
    (m : c∈bank.paper.base.support) :
    Config D h dir l r before (image bank c m) book.locate := by
  refine ⟨valid,(Symbolic.Rep.members prior.ready c m).1,prior.disjoint,prior.attached c m,
    bank.paper.owns c m,?_,?_,?_⟩
  · rw [occupied_eq];exact Books.occupied _ _ _
  · rw [occupied_eq];exact prior.charge
  · rw [occupied_eq];exact Books.live_bound prior.ready

variable {id : ℕ} {q₀ q₁ : Image c} {same : Bool}

def Entry (q : Image c) (slot : Word) (L : List Point) (id : ℕ) (same : Bool) :=
  ∃j,slot=.ptr j ∧ q.channels.reverse j=id ∧
    let entry := Labelled.entry q.manager id L
    entry.time=9 ∧ ∃p k,entry.ret=some (p,k,same)

theorem Look.entry (m : c∈bank.paper.base.support)
    (check : Look bank (s.reg 0) L id same) : Entry (image bank c m) (s.reg 0) L id same := by
  obtain ⟨j,slot,rows⟩ := check
  exact ⟨j,slot,rows c m⟩

inductive Signals (q₀ q₁ : Image c) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (output : List ℕ) : Local → Prop
  | idle (query : Entry q₀ (s.reg 0) L id true) (fields : q₁.channels=q₀.channels)
      (clear : ((assign (.clear 0) : Small).code 0).Runs s (s.put 0 .nil) 1 s.size) :
      Signals q₀ q₁ s d id L output (s.put 0 .nil)
  | edit {w m : Memory} {t : Local} {ids : List ℕ}
      (query : Entry q₀ (s.reg 0) L id false)
      (insert : (Borrowed.program d).Runs s ⟨w.regs,w.heap⟩
        (37*L.length+76) (s.size+2*L.length))
      (pass : let z := newLinks c q₀.manager q₁.manager q₀.channels w d L output
        z.ret=(ids,q₁.channels) ∧ z.time≤71*L.length+26*output.length+23)
      (repair : Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((output.length+1)*fee))
      (publish : deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost output.length)
        (w.heap.keys.card+output.length)) : Signals q₀ q₁ s d id L output t

theorem Body.project (call : Body bank s d id L ans links t)
    (a : c∈bank.paper.base.support) (b : c∈ans.state.base.support) :
    Signals (image bank c a) (image ⟨ans.state,links⟩ c b) s d id L ans.output t := by
  cases call with
  | idle query fields clear =>
    obtain ⟨_,eq,_⟩ := fields c b
    exact .idle (query.entry a) eq clear
  | edit query insert pass repair publish =>
    obtain ⟨_,eq⟩ := pass c b
    exact .edit (query.entry a) insert eq repair publish
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
