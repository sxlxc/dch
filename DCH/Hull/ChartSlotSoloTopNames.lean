module

public import DCH.Hull.ChartSlotSoloTopProtect
import Mathlib.Tactic

/-! The existing locators are kept at their original addresses. Fresh ones reside outside both sets of horizontal links and are valid on the final heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

variable {M : Rows 9} {L R : List Cell} {zs : List Promotion}
  {S T : Finset Point} {regs : FingerTree.Code.Registers} {es : List Item}
  (pass : Passed H J K M node dir l pre post L R x y xs zs)
  (old : State H regs S dir l r (L++y::R) es)
variable (safe : Protected dir l r (pre++x::post) es xs)

theorem Passed.existing (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es)
    (safe : Protected dir l r (pre++x::post) es xs)
    {c} (hc : c∈L++y::R) : Label M dir l r c (locate es c.point) := by
  let i := locate es c.point
  have token := label old hc
  have addr : i∈es.map Item.addr := by
    obtain ⟨e,he,_,_,loc⟩ := old.members (d:=false) hc
    exact List.mem_map.mpr ⟨e,he,loc.symm⟩
  have off : i≠node := by
    intro eq
    have rd : FingerTree.Code.read H i 2=some (.ptr i) := token.seen
    rw [eq,pass.original.1.count] at rd;cases rd
  have outside : i∉scope node (pre++x::post) := by
    intro hi
    exact (List.mem_cons.mp hi).elim off (safe.apart (.tail _ addr))
  have private_ : i∉scope l (L++y::R) := by
    intro hi
    rcases List.mem_cons.mp hi with eq|mem
    · exact token.off (.tail _ (List.mem_cons.mpr (.inl eq)))
    exact old.separate addr (by simpa only [addresses,List.append_nil] using mem)
  have shell : c.addr≠node := fun eq => pass.original.2.2 List.mem_cons_self
    (.tail _ (List.mem_map.mpr ⟨c,hc,eq⟩))
  have same := pass.older (i:=i) (read_live token.seen) outside private_
  exact ⟨⟨(pass.more (read_live token.owner) _ ⟨by decide,by decide,by decide,.inr shell⟩).trans token.owner,
    (same _).trans token.name,(same _).trans token.seen,(same _).trans token.left,
    (same _).trans token.right,(same _).trans token.parent⟩,token.off,token.separate⟩

theorem Passed.created (pass : Passed H J K M node dir l pre post L R x y xs zs)
    (old : State H regs S dir l r (L++y::R) es)
    {z : Promotion} (hz : z∈zs) : Label M dir l r z.source z.loc := by
  have private_ := pass.made.apart
  have fresh := pass.made.fresh _ hz
  have src : z.loc∈zs.map Promotion.loc := List.mem_map_of_mem hz
  have one : z.loc∉(above zs).map Cell.addr := by
    rw [slots];exact fun hi => private_.1 hi (List.mem_append_right _ src)
  have two : z.loc∉(aside zs).map Cell.addr := by
    rw [shells];exact fun hi => private_.2 hi src
  have left : z.loc∉scope node (pre++x::post) := fun hi =>
    fresh.2.2 (member pass.original.1.chain hi)
  have right : z.loc∉scope l (L++y::R) := fun hi =>
    fresh.2.2 (member pass.original.2.1 hi)
  have same (f) := (pass.source.away _ right two f).trans (pass.active.away _ left one f)
  have neq : z.shell≠node := fun eq => fresh.2.1 (eq.symm ▸ read_live pass.original.1.count)
  have token := (pass.made.issued _ hz).entry
  have own : FingerTree.Code.read M z.shell 2=some (.ptr z.loc) :=
    (pass.source.same _ _ (by decide) (by decide) (by decide) (.inr (by decide))).trans
      ((pass.active.same _ _ (by decide) (by decide) (by decide) (.inl neq) (.inr (by decide))).trans
        token.owner)
  exact ⟨⟨own,(same _).trans token.name,(same _).trans token.seen,
    (same _).trans token.left,(same _).trans token.right,(same _).trans token.parent⟩,
    fun h => fresh.2.2 (header_live old h),
    fun h => two (by rw [shells];exact List.mem_map.mpr ⟨z,hz,h.symm⟩)⟩

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
