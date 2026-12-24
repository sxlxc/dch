module

public import DCH.Hull.ChartSlotPeelShelterJoin
import Mathlib.Tactic

/-! Use the actual freshly allocated empty header as the top operand of the two-level controller. -/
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

theorem vacant (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight) :
    ∃leaf,FingerTree.Code.read H node 4=some (.ptr leaf) ∧
      Mint.Tree hs ranks d H (BlockState.vacant rep 1) leaf [] := by
  cases tree with
  | tip _ edge _ => have e := edge.unit;omega
  | @branch F _ a r i j A B child leaf root _ _ _ _ q lt _ _ _ _ =>
    have old := lt.controller
    have fresh : leaf∉ranks := fun here => q.fresh_ _ (by simp [Wire.Image.ownedRows]) (old here)
    have header := q.extractor
    have no : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun p hp => Finset.notMem_empty p (upperVertices_subset _ (mem_upperChain.mp hp)))
    have at_ : At d H ∅ leaf [] := ⟨header.thread,⟨trivial,no.symm,by simp⟩,by simpa using header.count,
      by simp [Paths]⟩
    have mem : Boundary ranks ∅ (BlockState.vacant rep 1) H leaf [] :=
      ⟨rfl,by change (∅ : Finset Point).card ≤ 1; simp,by simp,fresh,by simp,
        fun _ hit => extends_mem q.extends_ (old hit),by simp⟩
    exact ⟨leaf,Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩,
      .tip at_ mem (Finset.empty_subset _),by intro p hp; exact False.elim (Finset.notMem_empty p hp)⟩

def preserve : Script 38 6 := ops [.read 4 4 37,.read 37 0 37]
def openJoin : Routine 38 6 :=
  .seq 0 (Mint.pair.bank 1) (.seq 0 (preserve.code 0) (Check.gate.bank 1))

theorem preserve_runs (ok : Descent.Ready s H mate m frame) (root : s.reg 4=.ptr node)
    (at_ : FingerTree.Code.read H node 4=some (.ptr leaf)) (w : Word) :
    (preserve.code 0).Runs (retain s w) (retain s (.ptr leaf)) 4 s.size := by
  obtain ⟨v,rd,ptr⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨low,high⟩ := ok.packed_.at_ _ _ rd
  obtain ⟨a,ar,lo⟩ := low
  obtain ⟨b,br,hi⟩ := high
  have pair : a 4=.ptr (mate node) := lo 4
  have link : b 0=.ptr leaf := (hi 0).trans ptr
  have eq (x y : Word) : (retain s x).put 37 y=retain s y := by
    unfold retain Store.extend Store.put
    rw [PointerMachine.Store.mk.injEq]
    exact ⟨by funext i;fin_cases i <;> rfl,rfl⟩
  have reg (x) : (retain s x).reg 37=x := rfl
  have heap (x) : (retain s x).heap=s.heap := rfl
  have arg : (retain s w).reg 4=.ptr node := root
  have ev : preserve.exec (retain s w)=some (retain s (.ptr leaf)) := by
    simp [preserve,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,arg,heap,eq,reg,ok.lookup ar,ok.lookup br,pair,link]
  exact (preserve.sound 0 ev).1

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
