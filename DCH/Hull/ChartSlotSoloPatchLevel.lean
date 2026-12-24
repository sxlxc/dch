module

public import DCH.Hull.ChartSlotSoloPatchTables
import Mathlib.Tactic

/-! The upper counted chain and the output's downward links survive the lower publication. The same split witnesses disjointness and the exact old occurrence. -/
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

namespace Patch
open Merger.Physical.SourceSplice (build_chain)
variable {a node : ℕ} {pre post xs Y : List Cell} {d : JoinDelete.Physical.Directory}

theorem Installed.vertical (upd : Installed H K node pre post xs x) (issued : Issued q d H node y)
    (off : y.addr≠node) : Issued q d K node y := by
  obtain ⟨j,link,payload⟩ := issued.lower
  exact ⟨issued.stable,
    (upd.same _ _ (by decide) (by decide) (by decide) (.inl off) (.inr (by decide))).trans issued.parent,
    (upd.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans issued.handle,
    j,(upd.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans link,
    (upd.same _ _ (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans payload⟩

theorem Installed.above (upd : Installed H K node pre post xs x) (lower : Counted H node (pre++x::post))
    (chain : Merger.Physical.Chain H 1 xs) (upper : Counted H a Y)
    (apart : (a::Y.map Cell.addr).Disjoint ((node::(pre++x::post).map Cell.addr)++xs.map Cell.addr)) :
    Counted K a Y := by
  have same {i : ℕ} (hi : i∈a::Y.map Cell.addr) (f) := upd.away i
    (fun h => apart hi (List.mem_append_left _ h)) (fun h => apart hi (List.mem_append_right _ h)) f
  have front := upper.chain.forward.copy (fun _ hi => same hi _)
  refine ⟨⟨front,upper.chain.backward.copy (fun _ hi => same (by simpa using hi) _),
    upper.chain.unique,build_chain _ front.2 ?_⟩,(same List.mem_cons_self _).trans upper.count⟩
  intro c hc
  have cell := Merger.Physical.SourceSplice.Chain.hasPayload upper.chain.cells hc
  exact ⟨(same (.tail _ (List.mem_map_of_mem hc)) _).trans cell.1,
    Merger.Physical.SharedHandle.base_copy cell.2 (upd.base lower.chain chain cell.2)⟩

end Patch

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G M : Rows 9} {t : Descent.Machine} {pre post xs : List Cell}

theorem disjoint (res : Replaced fork x p side outside J a G t)
    (fresh : ∀c∈xs,c.addr∉J.keys) :
    (xs.map Cell.addr).Disjoint
      ((child::fork.fork.lower.map Cell.addr)++(root::fork.fork.upper.map Cell.addr)) := by
  have found {i node : ℕ} {Y} (old : Thread K node Y) (hi : i∈node::Y.map Cell.addr) : i∈K.keys := by
    rcases List.mem_cons.mp hi with rfl|mem
    · exact Merger.Physical.SharedHandle.Retained.read_live old.forward.1
    exact old.cells.live _ mem
  intro i hi hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
  apply fresh c hc
  rw [res.issued.same]
  exact (List.mem_append.mp hit).elim (found fork.lowerLevel.level) (found fork.parent.level)

theorem Replaced.top (res : Replaced fork x p side outside J a G t)
    (split_ : fork.fork.lower=pre++y::post)
    (chain : Merger.Physical.Chain G 1 xs) (fresh : ∀c∈xs,c.addr∉J.keys)
    (upd : Patch.Installed G M child pre post xs y) : Counted M root fork.fork.upper := by
  have top := res.level outside
  refine upd.above (split_ ▸ top.1) chain top.2 ?_
  intro i hi hit
  rcases List.mem_append.mp hit with low|new_
  · rw [←split_] at low
    rcases List.mem_cons.mp hi with rfl|high
    · rcases List.mem_cons.mp low with eq|lo
      · exact (List.nodup_cons.mp fork.fork.ownsNodes.1).1 (by simp [eq])
      exact fork.fork.headerApart List.mem_cons_self (by rw [List.map_append];exact List.mem_append_left _ lo)
    rcases List.mem_cons.mp low with rfl|lo
    · exact fork.fork.headerApart (.tail _ List.mem_cons_self) (by
        rw [List.map_append];exact List.mem_append_right _ high)
    exact fork.fork.disjointLevels lo high
  exact disjoint outside res fresh new_ (List.mem_append_right _ hi)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
