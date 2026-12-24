module

public import DCH.Hull.ChartSlotWireMapped
import Mathlib.Tactic

/-! The renamed source shells retain their owner pointers, reverse links, parents, and visible flags. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

theorem names_valid (emb : Embeds g ∅ H K) {z : Group}
    (old : Valid H i p base z.owners) :
    Valid K (g i) p (g base) (grouped g z).owners := by
  refine ⟨⟨renamed_read emb old.primary,?_⟩,?_,?_⟩
  · intro side
    rw [owners]
    have rd := renamed_read emb (old.shell side)
    cases eq : z.owners.atSide side <;> rw [eq] at rd <;> exact rd
  · obtain ⟨b,c,here,val⟩ := old.owned
    exact ⟨b,moved g c,by rw [owners,here];rfl,congrArg g val⟩
  · intro b y oc
    rw [owners] at oc
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp oc
    obtain ⟨pt,shell,⟨v,rd,xx,yy⟩⟩ := old.rows _ _ hc
    refine ⟨pt,renamed_read emb shell,_,emb.localRow _ _ rd,?_,?_⟩
    · rw [row_apply,xx];rfl
    · rw [row_apply,yy];rfl

theorem names_links (emb : Embeds g ∅ H K) {z : Group} (old : Merger.Physical.SharedHandle.Backlinks H i z.owners) :
    Merger.Physical.SharedHandle.Backlinks K (g i) (grouped g z).owners := by
  intro b y oc
  rw [owners] at oc
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp oc
  exact renamed_read emb (old _ _ hc)

theorem names_dir (emb : Embeds g ∅ H K)
    (old : Merger.Physical.SharedHandle.Directory H dir (headers l r)) :
    Merger.Physical.SharedHandle.Directory K (g dir) (headers (g l) (g r)) :=
  ⟨fun b => by cases b <;> exact renamed_read emb (old.header _),
    fun b => by have h := renamed_read emb (old.parent b);cases b <;> exact h⟩

theorem names_mark (g : Names) (seen : List Point)
    (nd : (es.map (fun e => e.group.primary.point)).Nodup) {e : Item} (he : e∈es) :
    markWord seen (es.map (mapped g)) e.group.primary.point=
      HeapFrame.word g (markWord seen es e.group.primary.point) := by
  rw [markWord,markWord,mapped_mem g nd he]
  split <;> rfl


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
