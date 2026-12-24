module

public import DCH.Hull.ChartSlotSoloThread
import Mathlib.Tactic

/-! Select the exact caller cache and visible slot on the heap returned by the descent, with no lookup by point coordinates. -/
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

def model (issued : Wire.Issued fork x p side J a)
    (outside : p∉(if side then S else T)) : Model :=
  let cache := fork.fork.lowerCache
  ⟨p,side,_,outside,issued.visible,fork.fork.childDir,cache.l,cache.r,cache.a,cache.b,
    cache.entries,cache.retained.regs⟩

theorem initial : (model issued outside).Ready J := by
  let cache := fork.fork.lowerCache
  change Merger.Physical.SharedHandle.Creation.Ready ⟨cache.retained.regs,J⟩
    (Descent.input p side (if side then S else T)) fork.fork.childDir cache.l cache.r cache.a
    cache.b cache.entries
  rw [←issued.input]
  exact issued.tables.low

theorem prior : (model issued outside).before=UpperChain (S∪T) := by
  rw [←Model.visible]
  exact (congrArg Merger.Inputs.visible issued.input.symm).trans (inputsAt_visible ..)

theorem chosen (issued : Wire.Issued fork x p side J a)
    (hx : x∈fork.fork.upper) (pt : x.point=p) :
    ∃y∈fork.fork.lower,y.point=p ∧ a.reg 3=.ptr y.addr ∧ a.reg 4=.ptr child := by
  obtain ⟨u,sent⟩ := issued.old
  obtain ⟨top,_,y,hy,point,ptr⟩ := (fork.high _ hx).1
  cases top with
  | true => cases hy
  | false =>
    change y∈fork.fork.lower at hy
    have middle := Wire.current fork.lowerLevel.level.cells (fun x h => (fork.low x h).2) hy
    cases issued.waiting with
    | next stk args pick _ =>
      obtain ⟨edge,cell⟩ := stk.one
      rw [sent.fixed (by decide)] at edge
      have eq := Option.some.inj (edge.symm.trans ptr)
      have level := (sent.keeps _ _ _ middle).level
      rw [←Word.ptr.inj eq] at level
      exact ⟨y,hy,point.trans pt,args.parent.trans eq,
        args.node.trans (Option.some.inj (cell.level.symm.trans level))⟩

theorem point_neq {L R : List Cell} (split_ : fork.fork.lower=L++y::R)
    (point : y.point=p) : ∀z∈L++R,z.point≠p := by
  have nd : (fork.fork.lower.map Cell.point).Nodup := by
    rw [fork.fork.lowerHull.points]
    exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [split_,List.map_append,List.map_cons,List.nodup_append] at nd
  intro z hz eq
  rcases List.mem_append.mp hz with h|h
  · exact nd.2.2 _ (List.mem_map_of_mem h) _ List.mem_cons_self (eq.trans point.symm)
  · exact (List.nodup_cons.mp nd.2.1).1 ((eq.trans point.symm) ▸ List.mem_map_of_mem h)

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
