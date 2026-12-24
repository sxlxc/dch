module

public import DCH.Hull.ChartSlotPeelController
import Mathlib.Tactic

/-! Construct families whose singleton stack cells are reserved for routed publication. -/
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

structure Tree (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (H : Rows 9) (l : Block rep)
    (node : ℕ) (X : List Cell) : Prop where
  family : Family hs ranks ∅ d H l node X
  empty : ∀p∈l.lines,∀f : Fin 9,f=3 ∨ f=4 ∨ f=5 →
    FingerTree.Code.read H (d.base p) f=some .nil

theorem Tree.nil (tree : Tree hs ranks d H l node X) (p) (h : p∈l.lines) :
    FingerTree.Code.read H (d.base p) 5=some .nil :=
  tree.empty _ h _ (.inr (.inr rfl))

theorem Tree.more (tree : Tree hs ranks d H l node X) (ext : Extends H J) :
    Tree hs ranks d J l node X :=
  ⟨tree.family.extend ext,fun _ h _ hf => Extends.read ext (tree.empty _ h _ hf)⟩

theorem Tree.change (tree : Tree hs ranks d H l node X) {e : JoinDelete.Physical.Directory}
    (same : ∀p∈l.lines,e.base p=d.base p) : Tree hs ranks e H l node X := by
  refine ⟨tree.family.change same,?_⟩
  intro q h;rw [same _ h];exact tree.empty _ h

theorem Tree.enlarge (tree : Tree hs ranks d H l node X) (ext : Extends H J)
    (fresh : p∉l.lines) :
    Tree hs ranks (withLeaf d p root base slot) J l node X :=
  (tree.more ext).change (fun q h => Function.update_of_ne
    (show q≠p from fun eq => fresh (eq ▸ h)) ..)

theorem Tree.ready (tree : Tree hs ranks d H l node X) (other : Tree hs ranks d H r i B) :
    Site.Earlier d H l.lines r.lines (fun _ => []) := by
  intro q h
  exact ⟨⟨(Finset.mem_union.mp h).elim (tree.nil q) (other.nil q),trivial⟩,
    trivial,by simp,by simp⟩

theorem combine (one : Tree hs ranks d H l i A) (two : Tree hs ranks d H r j B)
    (dis : Disjoint l.lines r.lines)
    (ext : Extends H J)
    (merged : Family hs ranks ∅ d J ((BlockState.primary hs).join l r).ret node X) :
    Tree hs ranks d J ((BlockState.primary hs).join l r).ret node X := by
  refine ⟨merged,?_⟩
  intro q h f hf
  rw [show ((BlockState.primary hs).join l r).ret.lines=l.lines∪r.lines from
    (BlockState.primary hs).join_set _ _ dis] at h
  exact Extends.read ext ((Finset.mem_union.mp h).elim (one.empty q) (two.empty q) f hf)

theorem initial (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (data_ : Singleton.Ready J node base slot p) (old : ranks⊆H.keys)
    (more : Extends H J) (closed : Lift.Closed H) (fresh : base∉H.keys) :
    Family hs ranks ∅ (withLeaf d p node base slot) J
      ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] := by
  have vacant : slot∉H.keys := by
    intro h
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp h
    cases Option.some.inj ((more _ _ rd).symm.trans data_.occurrence)
    exact fresh (closed _ _ rd 0 base rfl)
  have empty : node∉H.keys := by
    intro h
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp h
    cases Option.some.inj ((more _ _ rd).symm.trans data_.header)
    exact vacant (closed _ _ rd 1 slot rfl)

  refine .tip (at_root (Root.grown hs d data_))
    ⟨rfl,?_,?_,fun h => empty (old h),?_,fun _ h => extends_mem more (old h),by simp⟩
    (Finset.empty_subset _)
  · rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p];simp
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact Option.map_eq_some_iff.mpr ⟨_,data_.occurrence,rfl⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact fun h => vacant (old h)

def clean : Script 24 9 := ops [.assignment (.clear 6),.write 3 5 6,.write 3 4 6]
def program : Routine 24 9 := .seq 0 Lift.makeLeaf (clean.code 0)

theorem growing : Growing program :=
  Lift.growing_make_leaf.seq (script_effect true _ _) _

end Mint

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
