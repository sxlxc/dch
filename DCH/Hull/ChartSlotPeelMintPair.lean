module

public import DCH.Hull.ChartSlotPeelMintPacked
import Mathlib.Tactic

/-! Preserve the reserved stacks through actual balanced primary joins. -/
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

open Lift (Host Raw Start)
variable {z z' : Lift.Host 24} {base slot : ℕ}
namespace Mint

variable {src dst : Lift.Raw 24}

variable {src_ dst_ : Lift.Host 16}
open Prepare.Operand.Index (join_growing join_runs)
local notation "indexJoin" => Prepare.Operand.Index.join

theorem join_packed (one : Tree hs ranks d H l i A) (two : Tree hs ranks d H r j B)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (initial : Lift.Start src_ m frame H mate)
    (first : src_.reg 12=.ptr i) (second : src_.reg 15=.ptr j)
    (balanced : l.weight=r.weight) :
    let z := (BlockState.primary hs).join l r
    ∃t k K next node X,(Lift.program indexJoin).Runs src_ t (938*z.time) (src_.size+6*z.time) ∧
      Lift.Start t k frame K next ∧ Kept H m mate K k next ∧ Extends H K ∧
      Tree hs ranks d K z.ret node X ∧ t.reg 13=.ptr node ∧ Present z.ret := by
  let z := (BlockState.primary hs).join l r
  obtain ⟨b,child,leaf,node,go,ext,top,_,_,active,_,Y,joined⟩ :=
    join_runs (Lift.window src_ H) hs left right dis one.family two.family first second balanced
  have assembled := combine one two dis ext joined
  obtain ⟨t,k,g,K,next,run,post⟩ := Lift.translated join_growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready join_growing
  have final_ := Lift.renamed_opened (a:=b) opened post.image
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g b.reg := funext post.heap.ports
  have more := Lift.retained post.image ext initial.ready.1 post.held
  have lifted := assembled.rename post.image (fun _ h => post.held _ (one.family.controller h))

  refine ⟨t,k,K,next,g node,_,run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,more,
    lifted.change ?_,?_,active⟩
  · intro q hq
    rw [show z.ret.lines=l.lines∪r.lines from (BlockState.primary hs).join_set _ _ dis] at hq
    exact (post.held _ ((Finset.mem_union.mp hq).elim
      (fun h => one.family.base h) (fun h => two.family.base h))).symm
  change t.reg (Lift.reg 13)=_
  rw [post.heap.ports 13,row_apply,top];rfl

open SingletonEdit (small)
open Upward (restore restored)

def stage : Fragment := .seq Seal.prepare (ops [.assignment (.copy 4 12),.assignment (.copy 36 15)])
def staged (s : Machine) := ((Seal.prepared s).put 12 (s.reg 4)).put 15 (s.reg 36)
def finish : Fragment := .seq (assign (.copy 13 4)) restore
def finished (s : Machine) := restored (s.put 4 (s.reg 13))

def pair : Descent.Program :=
  .seq 0 (stage.code 0) (.seq 0 ((Lift.program indexJoin).bank 19) (finish.code 0))

set_option maxRecDepth 4096 in
theorem pair_runs (one : Tree hs ranks d H l i A) (two : Tree hs ranks d H r j B)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (balanced : l.weight=r.weight)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (lhs : s.reg 4=.ptr i) (rhs : s.reg 36=.ptr j) :

    let z := (BlockState.primary hs).join l r
    ∃u k J next node Y,pair.Runs s u (938*z.time+70) (s.size+6*z.time) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Cleanup.Safe s u ∧ Tree hs ranks d J z.ret node Y ∧
      u.reg 4=.ptr node ∧ Present z.ret := by
  have ev : stage.exec s=some (staged s) := rfl
  have init := (stage.sound 0 ev).1
  have initial : Lift.Start (small (staged s)) m frame H mate := by
    have no : Lift.Live H .nil := by intro _ eq;cases eq
    have here : Lift.Live H (s.reg 4) := by
      rw [lhs];intro z eq;cases Word.ptr.inj eq;exact read_live one.family.current.thread.forward.1
    have header : Lift.Live H (s.reg 36) := by
      rw [rhs];intro z eq;cases Word.ptr.inj eq;exact read_live two.family.current.thread.forward.1
    refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
    intro i;fin_cases i <;> first | exact no | exact here | exact header
  obtain ⟨b,k,J,next,node,Y,run,post,kept,more,tree,top,present⟩ :=
    join_packed one two left right dis initial lhs rhs balanced
  let file := Store.extra (R:=18) (K:=19) (staged s)
  let u := b.extend file
  have bank := (Lift.program indexJoin).bank_runs file run
  unfold small file at bank
  rw [Store.extend_base] at bank

  have end_ : finish.exec u=some (finished u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (finish.sound 0 end_).1)
  have time : stage.cost+finish.cost≤68 := by decide
  have le : u.size≤s.size+6*((BlockState.primary hs).join l r).time := run.output_size
  have bankSize : (Store.base (R:=18) (K:=19) (staged s)).size=s.size := rfl
  have same : (staged s).size=s.size := rfl
  refine ⟨finished u,k,J,next,node,Y,full_.mono (by omega) (by omega),
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,more,?_,tree,top,present⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

end Mint

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
