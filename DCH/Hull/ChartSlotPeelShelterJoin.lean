module

public import DCH.Hull.ChartSlotPeelShelterOpen
import Mathlib.Tactic

/-! Run a primary join and its density test from one shared machine state. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}


open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
open Merger.Physical.SharedHandle (base_copy)
variable {front back : Site}

namespace Answer

def joinChecked : Descent.Program := .seq 0 Mint.pair Check.gate

theorem join_runs (one : Mint.Tree hs ranks d H l i A) (two : Mint.Tree hs ranks d H r j B)
    (third : Mint.Tree hs ranks d H out n P) (left : Present l) (right : Present r)
    (dis : Disjoint l.lines r.lines) (sep : Disjoint out.lines (l.lines ∪ r.lines))
    (balanced : l.weight=r.weight) (nonempty : (l.lines∪r.lines).Nonempty)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (lhs : s.reg 4=.ptr i) (rhs : s.reg 36=.ptr j) :
    let z := (BlockState.primary hs).join l r
    ∃t k J next node X u K area last Y owner bs,
      Mint.pair.Runs s t (938*z.time+70) (s.size+6*z.time) ∧
      Mint.Tree hs ranks d J z.ret node X ∧ Present z.ret ∧
      Check.Completed hs ranks d node n frame z.ret out X P t J k next u K area last Y owner bs ∧
      Kept H m mate K area last ∧ Bind.Saved s u ∧
      joinChecked.Runs s u (938*z.time+71+time X bs+22) (s.size+6*z.time+peak X bs) ∧
      Activated hs ranks d node n owner z.ret out X Y P u K bs (938*z.time+71) (s.size+6*z.time) := by
  let z := (BlockState.primary hs).join l r
  obtain ⟨t,k,J,next,node,X,go,ready,kept,shut,more,safe,tree,root,present⟩ :=
    Mint.pair_runs one two left right dis balanced ok closed lhs rhs
  have joined : 1<z.ret.weight := by
    have positive := one.family.positive
    rw [show z.ret.weight=l.weight+r.weight from (BlockState.primary hs).join_weight ..]
    omega
  have ids : z.ret.lines=l.lines∪r.lines := (BlockState.primary hs).join_set _ _ dis
  rw [← ids] at nonempty sep
  obtain ⟨u,K,area,last,Y,owner,bs,actual⟩ :=
    Check.refresh tree (third.more more) sep joined ready shut root nonempty
  refine ⟨t,k,J,next,node,X,u,K,area,last,Y,owner,bs,go,tree,present,actual,?_⟩
  obtain ⟨v,_,same,_,pre,run,saved,route⟩ := actual
  have bound := go.output_size
  obtain ⟨a,b,c,e,f⟩ := saved
  refine ⟨kept.trans pre.kept,
    ⟨a.trans (safe _ (by simp)),b.trans (safe _ (by simp)),c.trans (safe _ (by simp)),
      e.trans (safe _ (by simp)),f.trans (safe _ (by simp))⟩,
    (Routine.seq_runs 0 go run).mono (by omega) (by omega),
    activate pre tree (third.more more) sep route _ _ (same.le.trans bound)⟩

theorem join_empty (one : Mint.Tree hs ranks d H l i A) (two : Mint.Tree hs ranks d H r j B)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (balanced : l.weight=r.weight) (empty : l.lines∪r.lines=∅)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (lhs : s.reg 4=.ptr i) (rhs : s.reg 36=.ptr j) :
    let z := (BlockState.primary hs).join l r
    ∃u k J next node X,joinChecked.Runs s u (938*z.time+93) (s.size+6*z.time) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Cleanup.Safe s u ∧ Mint.Tree hs ranks d J z.ret node X ∧
      u.reg 4=.ptr node ∧ Present z.ret ∧ z.ret.lines=∅ := by
  let z := (BlockState.primary hs).join l r
  obtain ⟨t,k,J,next,node,X,go,ready,kept,shut,more,safe,tree,root,present⟩ :=
    Mint.pair_runs one two left right dis balanced ok closed lhs rhs
  have joined : 1<z.ret.weight := by
    have positive := one.family.positive
    rw [show z.ret.weight=l.weight+r.weight from (BlockState.primary hs).join_weight ..]
    omega
  have ids : z.ret.lines=∅ := ((BlockState.primary hs).join_set _ _ dis).trans empty
  obtain ⟨u,run,post,top,keep,_⟩ := Check.stable tree.family joined ready root ids
  have le := go.output_size
  exact ⟨u,k,J,next,node,X,(Routine.seq_runs 0 go run).mono (by omega) (by omega),
    post,kept,shut,more,safe.trans keep,tree,top,present,ids⟩

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
