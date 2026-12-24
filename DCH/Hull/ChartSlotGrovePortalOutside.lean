module

public import DCH.Hull.ChartSlotGrovePortalTags
import Mathlib.Tactic

/-! An indexed parent call leaves all rows labelled by points outside the new parent set unchanged, except the scratch field. -/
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

open Operand.Index (Went)
variable {c : Store 16 9}

structure OutsideTree (D K : Rows 9) (S : Finset Point) : Prop where
  keys : D.keys⊆K.keys
  point : ∀x,Base D x → Base K x
  spare : Spare D K S

theorem OutsideTree.sibling (orig : Extends H D) (ok : OutsideTree D K v.chosen.lines) :
    Sibling v D K := by
  have ex := v.pair.extends_.trans orig
  have dis : Disjoint v.other.lines v.chosen.lines := by
    unfold Layer.chosen Layer.other
    cases v.side
    · exact v.apart.symm
    · exact v.apart
  apply sibling_clear
  have clear : Clear D K v.other.lines :=
    ⟨fun q hq => ok.spare q (Finset.disjoint_left.mp dis hq),ok.point⟩
  exact clear.restrict ex (Finset.Subset.refl _)

theorem OutsideTree.turn (ok : OutsideTree D s.heap v.chosen.lines)
    (orig : Extends H D) (blank : HeaderFields v) (call : Went v w s c skipped)
    (grows : s.heap.keys⊆c.heap.keys) :
    OutsideTree D c.heap v.lines := by
  have future := turn_future call orig
  refine ⟨ok.keys.trans grows,fun _ hx => future.point _ (ok.point _ hx),?_⟩
  intro q away i hi f ne
  have miss : q∉v.chosen.lines :=
    fun h => away (v.sides ▸ Finset.mem_union.mpr (.inl h))
  obtain ⟨_,a,_,_,more,step⟩ := call.record
  have live := ok.keys hi.live
  have off : i∉v.pair.issued.ownedRows := fun h => away (hi.owned blank orig h)
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  have eq := (step.repaired.frame _ (extends_mem more live) off).trans ((more _ _ rd).trans rd.symm)
  exact (congrArg (Option.map (fun u : Fin 9 → Word => u f)) eq).trans (ok.spare q miss i hi f ne)

theorem TaggedRow.occ (ext : Extends H D) (hx : x∈X) (ch : Merger.Physical.Chain H 1 X)
    (bound : Wire.word H x.addr 2=some (.ptr node)) (tagged : TaggedRow D x.addr pt) : pt=x.point :=
  tagged.located (x:=x) (chain_payload ch hx) ext (fun _ h => by cases Option.some.inj (h.symm.trans bound))

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
