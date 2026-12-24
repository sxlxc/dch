module

public import DCH.Hull.ChartSlotPeelGate
import Mathlib.Tactic

/-! The costed density branch for fresh upper mergers, including nonconvex survivor sets. -/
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
open JoinDelete (chain_length needsExtraction)
open JoinDelete.Physical.ExtractorGate (Counts)
namespace Check

variable {src dst : Lift.Raw 24}

variable {src_ dst_ : Lift.Host 16}
open Prepare.Operand.Index (join_growing join_runs)
local notation "indexJoin" => Prepare.Operand.Index.join

theorem needed : needsExtraction S ∅ ↔ S.Nonempty := by
  rw [needsExtraction,Finset.union_empty,Finset.card_empty]
  constructor
  · intro h
    by_contra n
    have eq : vertexFinset S=∅ := Finset.eq_empty_of_forall_notMem (by
      intro q hq
      exact n ⟨q,upperVertices_subset _ (mem_vertexFinset.mp hq)⟩)
    rw [eq,Finset.card_empty] at h
    omega
  intro h
  have length := List.length_pos_iff.mpr (Lift.nonempty_chain h)
  rw [chain_length] at length;omega

theorem stable (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight)
    (ok : Descent.Ready s H mate m frame) (root : s.reg 4=.ptr node)
    (empty : l.lines=∅) :
    ∃t,gate.Runs s t 22 s.size ∧ Descent.Ready t H mate m frame ∧
      t.reg 4=.ptr node ∧ Cleanup.Safe s t ∧ t.size=s.size := by
  obtain ⟨child,leaf,count⟩ := counts tree joined
  obtain ⟨act,ready,top,safe,same,guarded⟩ := inspect_runs ok count root
  have no : ¬needsExtraction l.lines ∅ := by rw [needed,empty];simp
  rw [decide_eq_false no] at guarded
  have idle := Routine.branch_runs (P:=launch) (Q:=.skip ..) guarded (Routine.skip_runs _)
  exact ⟨_,(Routine.seq_runs 0 act idle).mono le_rfl (by rw [same];simp),
    ready,top,safe,same⟩

def Completed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node i : ℕ) (frame : Rows 6)
    (l r : Block rep) (X B : List Cell) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) (u : Machine) (K : Rows 9) (area : Rows 6)
    (last : ℕ → ℕ) (Y : List Cell) (owner : ℕ) (bs : List Bill) :=
  ∃t,(inspect.code 0).Runs s t 20 s.size ∧ t.size=s.size ∧ guard_.target t=some true ∧
    Prepared hs ranks d node owner frame X Y l t H m mate u K area last bs ∧
    gate.Runs s u (time X bs+22) (s.size+peak X bs) ∧ Bind.Saved s u ∧
    Route hs ranks d owner node i l r Y B (Bind.window u K) (fun _ => [])

theorem refresh (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H) (root : s.reg 4=.ptr node) (nonempty : l.lines.Nonempty) :
    ∃u K area last Y owner bs,
      Completed hs ranks d node i frame l r X B s H m mate u K area last Y owner bs := by
  obtain ⟨child,leaf,count⟩ := counts tree.family joined
  obtain ⟨act,ready,top,safe,same,guarded⟩ := inspect_runs ok count root
  rw [decide_eq_true (needed.mpr nonempty)] at guarded
  obtain ⟨u,K,area,last,Y,owner,bs,run⟩ := launch_runs tree.family joined ready closed top

  have take := Routine.branch_runs (P:=launch) (Q:=.skip ..) guarded run.run
  have cmd := Routine.seq_runs 0 act take
  obtain ⟨a,b,c,e,f⟩ := run.preserved
  exact ⟨u,K,area,last,Y,owner,bs,_,act,same,guarded,run,
    cmd.mono (by omega) (by rw [same];omega),
    ⟨a.trans (safe _ (by simp)),b.trans (safe _ (by simp)),c.trans (safe _ (by simp)),
      e.trans (safe _ (by simp)),f.trans (safe _ (by simp))⟩,
    run.routing tree.family third.family sep (tree.ready third)⟩

end Check

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
