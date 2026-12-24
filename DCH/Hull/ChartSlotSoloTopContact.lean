module

public import DCH.Hull.ChartSlotSoloTopIssue
import Mathlib.Tactic

/-! The backlink left by this execution, rather than an extra locator lookup, names the upper occurrence. The counted upper node and all its links still identify the same directory. -/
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

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
theorem Resident.selected (ok : Resident outside res pre post xs y u M)
    (hx : x∈fork.fork.upper) (pt : x.point=p) :
    u.reg 2=.ptr y.addr ∧ u.reg 4=.ptr child ∧ FingerTree.Code.read M y.addr 4=some (.ptr x.addr) := by
  obtain ⟨z,hz,eq,slot,node⟩ := chosen res.issued hx pt
  have same : z=y := by
    rw [ok.split_] at hz
    simp only [List.mem_append,List.mem_cons] at hz
    rcases hz with inL|same|inR
    · exact (point_neq ok.split_ ok.old z (List.mem_append_left _ inL) eq).elim
    · exact same
    · exact (point_neq ok.split_ ok.old z (List.mem_append_right _ inR) eq).elim
  subst z
  refine ⟨(ok.ports.kept 2 (by decide)).trans (res.registers.slot.trans slot),
    (ok.ports.kept 4 (by decide)).trans (res.registers.parent.trans node),?_⟩
  have back : FingerTree.Code.read J y.addr 4=some (.ptr x.addr) := by
    cases res.issued.waiting with
    | next stk args _ _ =>
      have h := Word.ptr.inj (Option.some.inj (congrArg some (args.parent.symm.trans slot)))
      cases stk with
      | more _ _ _ _ ptr tail =>
        cases tail
        rw [←h];exact ptr
  have live := read_live back
  have away : y.addr∉xs.map Cell.addr := by
    intro found
    obtain ⟨v,hv,addr⟩ := List.mem_map.mp found
    exact ok.fresh v hv (addr.symm ▸ live)
  exact (ok.patch.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inl away)).trans
    ((res.result.heap.same _ live _ (.inr (by decide)) (.inr (by decide))).trans back)

theorem Resident.cover (ok : Resident outside res pre post xs y u M)
    {z : Cell} (hz : z∈fork.fork.upper) :
    FingerTree.Code.read M z.addr 2=some (.ptr root) ∧
    FingerTree.Code.read M z.addr 3=some (.ptr (locate fork.fork.upperCache.entries z.point)) ∧
    FingerTree.Code.read M root 0=some (.ptr fork.fork.topDir) := by
  obtain ⟨v,sent⟩ := res.issued.old
  have prior := Wire.current fork.parent.level.cells (fun c hc => (fork.high c hc).2) hz
  have level := (sent.keeps _ _ _ prior).level
  have less : z.addr≠child := by
    intro e
    apply fork.fork.headerApart (.tail _ List.mem_cons_self)
    rw [List.map_append];exact List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,e⟩)
  have private_ : z.addr∉(model res.issued outside).es.map Item.addr := by
    intro hit
    apply fork.fork.cacheApart (List.mem_append_left _ (List.mem_append_right _ hit))
    rw [List.map_append];exact List.mem_append_right _ (List.mem_map_of_mem hz)
  have fixed {i f w} (rd : FingerTree.Code.read K i f=some w) (hf : f=0 ∨ f=3) :
      FingerTree.Code.read M i f=some w := by
    have mid := (sent.fixed (by omega)).trans rd
    exact (ok.patch.same i f (by omega) (by omega) (by omega) (.inr (by omega)) (.inr (by omega))).trans
      ((res.result.heap.same _ (read_live mid) f (.inr (by omega)) (.inr (by omega))).trans mid)
  exact ⟨(ok.patch.same _ _ (by decide) (by decide) (by decide) (.inl less) (.inr (by decide))).trans
    ((res.result.heap.same _ (read_live level) _ (.inr (by decide)) (.inl private_)).trans level),
    fixed (fork.location_high hz).handleAt (by decide), fixed (fork.location_high hz).directory (by decide)⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
