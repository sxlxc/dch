module

public import DCH.Hull.ChartSlotGrovePeerActive
public import DCH.Hull.ChartSlotGroveIndexHeads
import Mathlib.Tactic

/-! One upward turn preserves all addresses outside the edited block. The empty extractor retains its original row verbatim. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

open Merger.Physical.SharedHandle.Alignment (Item)
variable {I : Merger.Inputs} {dir : ℕ}

open Operand.Index

theorem Sound.turn (prior : Sound K s.heap v.chosen.lines)
    (orig : Extends H K) (call : Went v w s t skipped)
    (grows : s.heap.keys⊆t.heap.keys) : Sound K t.heap v.lines := by
  refine ⟨prior.toOutsideTree.turn orig v.privateHeaders call grows,?_⟩
  intro i hi avoid f guard
  obtain ⟨_,a,_,_,more,step⟩ := call.record
  by_cases leaf : i=v.leaf
  · subst i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,res,put,scan,_⟩ := step.record
    simp only [Wire.word,FingerTree.Code.read,(kept_leaf res put scan).header,
      orig _ _ v.pair.extractor.header]
  have off : i∉v.pair.issued.ownedRows := by
    intro mem
    obtain ⟨q,hq,tag⟩ := active v orig mem leaf
    exact avoid _ hq tag
  have present := prior.keys hi
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp present
  have eq := (step.repaired.frame _ (extends_mem more present) off).trans ((more _ _ rd).trans rd.symm)
  exact (congrArg (Option.map (fun u : Fin 9 → Word => u f)) eq).trans
    (prior.stay i hi (fun q hq => avoid q (v.sides ▸ Finset.mem_union.mpr (.inl hq))) f guard)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
