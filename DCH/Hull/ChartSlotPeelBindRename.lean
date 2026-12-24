module

public import DCH.Hull.ChartSlotPeelRoute
import Mathlib.Tactic

/-! Transfer the ownership pass through the chart's physical allocation map. -/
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
variable {g : Names} {h h' : Lift.Host 16}
namespace Bind

theorem renameMeta (out : Meta H J) (image : Embeds g ∅ J K)
    (closed : Lift.Closed H) (held : ∀i∈H.keys,g i=i) : Meta H K := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact held _ hi ▸ image.member (out.keys hi)
  · intro x base
    have live : x.base∈H.keys := Finmap.mem_of_lookup_eq_some base.choose_spec.1
    obtain ⟨r,rd,a,b⟩ := out.point _ base
    have at_ := image.localRow _ _ rd
    rw [held _ live] at at_
    refine ⟨_,at_,?_,?_⟩
    · rw [row_apply,a];rfl
    rw [row_apply,b];rfl
  intro i hi off
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
  have hit := image.localRow _ _ ((out.same _ hi off).trans rd)
  have eq : HeapFrame.row g v=v := funext fun j => Lift.live_fixed (closed _ _ rd j) held
  rw [held _ hi,eq] at hit
  exact hit.trans rd.symm

theorem renameStack {slots : List ℕ} (old : LocatorStack.Stack H i slots)
    (out : LocatorStack.Stack J i slots) (image : Embeds g ∅ J K)
    (held : ∀j∈H.keys,g j=j) : LocatorStack.Stack K i slots := by
  have valid (j) (hj : j∈i::slots) := held j (JoinFork.stack_live old j hj)

  have eq : slots.map g=slots := by
    suffices slots.map g=slots.map id by simpa
    exact List.map_congr_left fun j hj => valid _ (.tail _ hj)
  have above := Lift.renamed_links image out.down
  have below := Lift.renamed_links image out.up
  rw [List.map_cons,valid _ List.mem_cons_self,eq] at above
  rw [List.map_reverse,eq] at below
  refine ⟨above,below,?_,out.unique⟩
  intro j hj
  have here := renamed_read image (out.bases j hj)
  rw [valid _ (.tail _ hj),HeapFrame.word,valid _ List.mem_cons_self] at here
  exact here

theorem Result.rename (run : Result d a b Y owner node)
    (hull : Merger.Physical.Chain a.heap 1 Y) (root : node∈a.heap.keys)
    (image : Embeds g ∅ b.heap c.heap) (held : ∀i∈a.heap.keys,g i=i)
    (closed : Lift.Closed a.heap) (ports : c.reg=HeapFrame.row g b.reg) :
    Result d a c Y (g owner) node := by
  have names (y) (hy : y∈Y) : g y.addr=y.addr ∧ g y.base=y.base := by
    obtain ⟨addr,base⟩ := Chain.hasPayload hull hy
    exact ⟨held _ (read_live addr),held _ (Finmap.mem_of_lookup_eq_some base.choose_spec.1)⟩
  have list_ : Y.map (moved g)=Y := by
    suffices Y.map (moved g)=Y.map id by simpa
    apply List.map_congr_left
    intro y hy
    simp [moved,(names y hy).1,(names y hy).2]

  have th := Lift.renamed_thread image run.placed.thread
  rw [list_] at th
  refine ⟨⟨th,renamed_read image run.placed.count,run.placed.points,run.placed.bases,?_⟩,?_,
    renamed_read image run.blank,?_,?_,?_,renameMeta run.changed image closed held,
    fun i slots st => renameStack st (run.history i slots st) image held,?_,?_⟩
  · intro y hy
    have idx := renamed_read image (run.placed.index y hy)
    rw [(names y hy).2,HeapFrame.word,(names y hy).1] at idx
    exact idx
  · intro y hy
    have own := renamed_read image (run.owns y hy)
    rw [(names y hy).2] at own
    exact own
  · rw [ports,row_apply,run.leftReg];rfl
  · rw [ports,row_apply,run.rightReg,HeapFrame.word,held _ root]
  · intro live
    exact run.fresh (g.injective (held _ live) ▸ live)
  · intro i f hf nil_
    have dark := renamed_read image (run.dark i f hf nil_)
    rw [held _ (read_live nil_)] at dark
    exact dark
  have size : c.size=b.size := by simpa [Store.size] using image.card
  exact size.trans run.size

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
