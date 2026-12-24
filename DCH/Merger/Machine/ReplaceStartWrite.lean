module

public import DCH.Merger.Machine.ReplaceStartCommands
public import DCH.Merger.Machine.LostEqualityFeed

/-! The static construction emits the rows from right to left.
It uses the same four ports, site allocation code and marked-row
invariant as replacement. The empty suffix has a null successor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

namespace Writer
variable {owner : SiteKey→ℕ} {pub : Point→EndRow} {P : Set ℕ}
    {ds : List Draft} {xs : List SiteRow} {st : Stamps} {t : Mem}

def beginAt (h : Storage) : Mem := ⟨fun _ => .nil,h⟩

def stepCost := 14+(1+1+fillSite.cost)

/-- Each stack entry charges for argument loads, link test and
advance, push and pop, call and disposal of the four-word packet.
The emitter pays its own allocation and field writes. -/
def run (h : Storage) : List GuardArgs → TimeM ℕ Mem
  | [] => do TimeM.tick 2; pure (beginAt h)
  | a::as_ => do
    TimeM.tick stepCost
    let tail ← run h as_
    pure (emission (a.load tail))

theorem time (h : Storage) (as_ : List GuardArgs) :
    (run h as_).time=stepCost*as_.length+2 := by
  induction as_ with
  | nil => simp [run]
  | cons a as_ ih =>
    rw [run]
    simp only [TimeM.time_tick,TimeM.time_bind,TimeM.time_pure,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    omega

inductive Executes (h : Storage) : List GuardArgs → Mem → Prop
  | done : Executes h [] (beginAt h)
  | step {args : List GuardArgs} {t : Mem} (a : GuardArgs)
      (tail : Executes h args t)
      (alloc : emitSite.Runs (a.load t) (emission (a.load t)) (1+1+fillSite.cost) (t.size+1)) :
      Executes h (a::args) (emission (a.load t))

structure Output (h : Storage) (P : Set ℕ) (owner : SiteKey→ℕ) (pub : Point→EndRow)
    (ds : List Draft) (t : Mem) (xs : List SiteRow) (st : Stamps) : Prop where
  executes : Executes h (ds.map (Draft.args owner pub)) t
  space : Allocated h t.heap (xs.map SiteRow.addr)
  built : EqualityIndex.Built t.heap P owner pub .nil ds xs st
  top : t.reg 52=headTo .nil xs

theorem emit (h : Storage) (ds : List Draft) (data : ∀q∈ds,Draft.Ready h P pub q)
    (reserved : ∀i∈P,i∈h.keys) (valid : ∀q∈ds,owner q.key∈h.keys) :
    ∃xs st,Output h P owner pub ds (run h (ds.map (Draft.args owner pub))).ret xs st := by
  induction ds with
  | nil => exact ⟨[],[],.done,.nil,⟨trivial,trivial,rfl,rfl,rfl,.nil⟩,rfl⟩
  | cons v vs ih =>
    obtain ⟨xs,st,old⟩ := ih (fun _ m => data _ (.tail _ m)) (fun _ m => valid _ (.tail _ m))
    let t := (run h (vs.map (Draft.args owner pub))).ret
    let a := Draft.args owner pub v
    let s := a.load t
    have built := old.built
    have curr : Draft.Ready s.heap P pub v := Draft.Ready.allocated old.space (data _ List.mem_cons_self)
    have ends (x y) (m : v.ends=some (x,y)) :
        s.reg 71=.ptr y.addr ∧ x.Stored s.heap ∧ y.Stored s.heap := by
      refine ⟨?_,curr.faces _ _ m⟩
      change v.right=_
      simp [Draft.right,m,name]
    obtain ⟨call,links,names,marks,al,first,_⟩ := emit_marked s P pub v.key v.ends (owner v.key)
      .nil _ xs st built.links built.stamps built.cells built.marks (.inl rfl)
      (base_live old.space (valid _ List.mem_cons_self)) (fun i m => base_live old.space (reserved i m))
      rfl rfl rfl ends curr.public_ curr.refs old.top
    refine ⟨⟨fresh s,v.ends⟩::xs,(fresh s,owner v.key)::st,.step a old.executes call,
      append_allocations old.space al,⟨links,names,?_,?_,?_,marks⟩,first⟩
    · simp only [List.map_cons,built.cells]
    · simp only [List.map_cons,built.owners]
    · simp only [List.map_cons,built.ends]

end Writer

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
