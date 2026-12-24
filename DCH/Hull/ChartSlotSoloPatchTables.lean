module

public import DCH.Hull.ChartSlotSoloPatchReady
import Mathlib.Tactic

/-! Both merger tables remain represented after patching. The left-child pointer certifies that the counted node cannot coincide with either private directory. -/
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
open Merger.Physical.SharedHandle.Retained (read_live)
variable {G M : Rows 9} {t : Descent.Machine} {pre post xs : List Cell}

theorem Replaced.address (res : Replaced fork x p side outside J a G t) :
    FingerTree.Code.read G child 3=some (.ptr l) := by
  obtain ⟨u,sent⟩ := res.issued.old
  have before : FingerTree.Code.read K child 3=some (.ptr l) :=
    Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩
  have mid := (sent.fixed (f:=3) (by decide)).trans before
  exact (res.result.heap.same _ (read_live mid) _ (.inr (by decide)) (.inr (by decide))).trans mid

theorem Replaced.private_ (res : Replaced fork x p side outside J a G t)
    (fresh : ∀c∈xs,c.addr∉J.keys) :
    fork.privateRows.Disjoint (fork.fork.lower.map Cell.addr++xs.map Cell.addr) := by
  intro i hi hit
  rcases List.mem_append.mp hit with old|new_
  · exact fork.fork.cacheApart hi (by rw [List.map_append];exact List.mem_append_left _ old)
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp new_
  apply fresh c mem
  rw [res.issued.same]
  rcases List.mem_append.mp hi with low|high
  · exact fork.lower_live low
  · exact fork.upper_live high

theorem lower_rows (q : Model) :
    [q.dir,q.l,q.r]++addresses q.outA q.outB++q.survivors.map Item.addr ⊆
      [q.dir,q.l,q.r]++addresses q.A q.B++q.es.map Item.addr := by
  intro i hi
  simp only [List.mem_append] at hi ⊢
  rcases hi with (hdr|src)|entry
  · exact .inl (.inl hdr)
  · apply Or.inl;apply Or.inr
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp src
    apply List.mem_map.mpr
    refine ⟨v,?_,eq⟩
    cases dir : q.right <;> simp [Model.outA,Model.outB,dir] at hv <;> simp [hv]
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp entry
    exact .inr (List.mem_map.mpr ⟨e,(Model.kept.mp he).1,eq⟩)

def AtTop (fork : Mounted H K d S T A B l r child leaf root) (M : Rows 9) :=
  let c := fork.fork.upperCache
  Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,M⟩
    (inputsAt false (S∪T) ∅) fork.fork.topDir c.l c.r c.a c.b c.entries

theorem Replaced.tables (res : Replaced fork x p side outside J a G t)
    (src : Children H d S T l r A B) (split_ : fork.fork.lower=pre++y::post)
    (chain : Merger.Physical.Chain G 1 xs) (fresh : ∀c∈xs,c.addr∉J.keys)
    (upd : Patch.Installed G M child pre post xs y) :
    (model res.issued outside).Next M ∧ AtTop fork M := by
  let q := model res.issued outside
  have data : Counted G child (pre++y::post) := split_ ▸ res.level.1
  have apart := res.private_ outside fresh
  rw [split_] at apart
  have off (i dir) (private_ : i∈fork.privateRows)
      (edge : FingerTree.Code.read G dir 3=some (.ptr i)) : child≠dir := by
    intro eq
    rw [←eq,res.address outside] at edge
    cases edge
    exact fork.fresh _ private_ (read_live src.lhs.forward.1)
  have top : AtTop fork G := res.upper
  have bottom := res.result.next
  constructor
  · apply upd.source data chain bottom
    · exact off _ _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (.tail _ List.mem_cons_self)))) (bottom.directory.header false)
    · exact fun _ hi => apart (List.mem_append_left _ (lower_rows q hi))
  · apply upd.source data chain (regs:=fork.fork.upperCache.retained.regs) top
    · exact off _ _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (.tail _ List.mem_cons_self)))) (top.directory.header false)
    · exact fun _ hi => apart (List.mem_append_right _ hi)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
