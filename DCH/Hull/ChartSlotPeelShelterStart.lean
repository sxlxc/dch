module

public import DCH.Hull.ChartSlotPeelShelter
import Mathlib.Tactic

/-! Both child trees can be projected off the mutable extractor before the two physical attachments. -/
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

variable {leaf_ : ℕ}
open Peeling.Reserved (Shells slots)

theorem cropped (h : Split hs ranks d node leaf_ frame X Y l s H m mate t J k next bs)
    (tree : Family hs ranks ∅ d H l node X)
    (other : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines) :
    let D := clearedRows J (Y.map Cell.addr)
    ∃Z,∃hidden : Block rep,hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
      Family hs ranks ∅ d D hidden node Z ∧
      Family hs ranks ∅ d D r i B ∧ Extends D J := by
  obtain ⟨Z,hidden,low,lines,mass⟩ := h.guarded
  have high := h.reserved other sep
  have shells : Shells J (Y.map Cell.addr) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact ⟨_,(Chain.hasPayload h.tape.chain hy).1⟩
  have pair := Disjoint.mono_left tree.controller (Reserved.apart h.fresh).symm
  refine ⟨_,_,lines,mass,Reserved.crop low shells pair,Reserved.crop high shells pair,?_⟩
  intro i v rd
  rw [clearedRows_lookup] at rd
  split at rd
  · cases rd
  exact rd

theorem shelter (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
    (tree : Family hs ranks ∅ d H l node X)
    (other : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines)
    (attached : Site.Attached d K first second a j n l.lines r.lines P Q (fun _ => []) b)
    (change : Site.Lit b.heap c.heap Q)
    (payload : Merger.Physical.Chain b.heap 1 Q)
    (front : Site) :
    ∃G Z,∃hidden : Block rep,hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
      Family hs ranks ∅ d G hidden node Z ∧
      Family hs ranks ∅ d G r i B ∧
      Shelter G K (front.movedTo c.heap) owner Y (slotsOf P Q) := by
  obtain ⟨t,J,k,nxt,leaf,_,res,_,stage,_⟩ := h.phases
  obtain ⟨Z,hidden,lines,mass,below,right,ext⟩ := cropped res tree other sep
  let G := clearedRows J (Y.map Cell.addr)
  have keep := (Meta.extend_ ext).trans stage.changed
  have sub : G.keys⊆K.keys := keep.keys
  have old : ClearSlots G (fun _ => []) := by intro q i hi;cases hi
  have first_ := old.grow (Y:=P)
    (fun _ hp hit => (attached.setup.newA _ hp).2.2 (sub hit))
  refine ⟨G,Z,hidden,lines,mass,below,right,sub,
    (keep.trans (after_publish attached)).trans (Answer.lit change payload),?_,
    first_.grow (fun _ hq hit => (attached.setup.newB _ hq).2.2 (sub hit))⟩
  intro i hi present
  rw [show G.keys=J.keys\(Y.map Cell.addr).toFinset from clearedRows_keys _ _] at present
  obtain ⟨live,off⟩ := Finset.mem_sdiff.mp present
  rcases List.mem_cons.mp hi with rfl|mem
  · exact stage.fresh live
  exact off (List.mem_toFinset.mpr mem)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
