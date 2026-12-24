module

public import DCH.Hull.ChartRankSegment
public import DCH.Hull.ChartSlotPreserve
import Mathlib.Tactic

/-! Expose the segment the rank update will modify. A fresh final
header cannot alias any issued slot or any earlier header. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {q : Slot.Mem} {r : Route h} {rest : List (Route h)} {e : Slot.Table h}
  {a : ℕ} {js pre ys : List ℕ} {y z : Rows 6}

theorem Extension.prefix (ext : Extension m k ys js)
    (tab : Table e.addr m ids bs) (pool : e.Valid m) (sep : Slot.Separated e ids)
    (unique : ids.Nodup) (suf : js.Nodup) (split : pre++ys=ids) :
    (pre++js).Nodup ∧ Slot.Separated e (pre++js) ∧
      (∀i∈pre,Word.ptr i≠front ys .nil) := by
  subst ids
  obtain ⟨nd,_,apart⟩ := List.nodup_append.mp unique
  refine ⟨List.nodup_append.mpr ⟨nd,suf,?_⟩,sep.grow pool ?_,fun i hi eq =>
    apart i hi i (Arena.front_mem eq) rfl⟩
  · intro i hi j hj eq
    subst j
    rcases ext.span _ hj with old|fresh
    · exact apart i hi i old rfl
    · exact fresh (tab.live _ (List.mem_append_left _ hi))
  · intro i hi
    rcases List.mem_append.mp hi with old|top
    · exact .inl (List.mem_append_left _ old)
    · exact (ext.span i top).imp_left (List.mem_append_right _)

theorem prepared (ok : Slot.Ready e m q ids bs g r rest)
    (ext : Extension m k (ids.drop (plan g bs).levels) (a::js))
    (suf : (a::js).Nodup)
    (top : HeaderAt e.addr k a (plan g bs).first (front js .nil))
    (tail : Table e.addr k js (plan g bs).tail) :
    let p := plan g bs
    let pre := ids.take p.levels
    Segment e.addr k pre (ids.drop p.levels) a js p.first p.tail r ∧
      Slot.Separated e (pre++a::js) := by
  obtain ⟨nd,sep,stop⟩ := ext.prefix ok.header ok.pool.table ok.separated ok.headers suf
    (List.take_append_drop _ _)
  obtain ⟨_,live,other,_⟩ := ok.active
  refine ⟨⟨(ok.header.prefix _).move ?_,stop,top,tail,nd,ext.live live,?_,other,
    ok.first.mono ?_⟩,sep⟩
  · exact fun i hi => ext.kept _ (ok.header.live _ (List.mem_of_mem_take hi))
  · exact fun hi => sep _ hi _ ok.known rfl
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    have names := ok.names
    rw [flatten_finish] at names
    exact ext.kept _ (ok.pool.table.mem (names _ (.tail _ (List.mem_append_left _ hv))))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
