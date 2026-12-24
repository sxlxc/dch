module

public import DCH.Merger.Machine.RetainedMap
import Mathlib.Tactic

/-! Recover all operands of the retained-point branch from a previously
published two-source state and the actual replacement packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

theorem side_in {d : Bool} {A B : List Cell} {v : Cell} (hv : v∈cells d A B) : v∈A++B := by
  cases d <;> first | exact List.mem_append_left _ hv | exact List.mem_append_right _ hv

theorem payload_old {m I dir l r A B es} (s : Ready m I dir l r A B es) {z : Cell} (hz : z∈A++B) :
    HasPayload m.heap z := (List.mem_append.mp hz).elim (Chain.hasPayload s.roots.leftSource.cells) (Chain.hasPayload s.roots.rightSource.cells)

theorem read_live {h : Storage} {i f w} (pr : FingerTree.Code.read h i f=some w) : i∈h.keys := by
  obtain ⟨_,lk,_⟩ := fetch pr
  exact Finmap.mem_of_lookup_eq_some lk

theorem root_live {m I dir l r A B es} (s : Ready m I dir l r A B es) {i : ℕ} (hi : i∈[dir,l,r]) : i∈m.heap.keys := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact read_live s.roots.leftHeader
  · exact read_live s.roots.leftSource.forward.1
  · exact read_live s.roots.rightSource.forward.1

theorem extend_patch {h k : Storage} (e : Extends h k) : Patch h k [] :=
  ⟨fun _ _ _ _ => Extends.read e,fun _ _ => Extends.read e,fun _ _ _ _ => Extends.read e⟩

def opposite (d : Bool) (A B : List Cell) (old : Cell) := Partners.partner old.point (cells (!d) A B)

theorem occurrence_old {m I dir l r A B es} (s : Ready m I dir l r A B es) {d old} (hv : old∈cells d A B) :
    occurrences A B old.point=owners d old (opposite d A B old) := by
  have eq := partner_eq (s.order d) hv
  cases d <;> simp_all [occurrences,owners,opposite,cells]

theorem other_apart {m I dir l r A B es} (s : Ready m I dir l r A B es) {d old y}
    (hv : old∈cells d A B) (hy : opposite d A B old=some y) : y.addr≠old.addr := by
  have mem : y∈cells (!d) A B := List.mem_of_find?_eq_some hy
  have cross := (List.nodup_append.mp (List.map_append ▸ (show ((A++B).map Cell.addr).Nodup from s.shells))).2.2
  cases d with
  | false => exact fun eq => cross _ (List.mem_map_of_mem (f:=Cell.addr) hv) _ (List.mem_map_of_mem (f:=Cell.addr) mem) eq.symm
  | true => exact fun eq => cross _ (List.mem_map_of_mem (f:=Cell.addr) mem) _ (List.mem_map_of_mem (f:=Cell.addr) hv) eq

structure Context (s m : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (d : Bool) (old x : Cell) : Prop where
  ready : Ready s I dir l r A B es
  mem : old∈cells d A B
  oldHeap : Extends s.heap m.heap
  fresh : x.addr∉s.heap.keys
  packet : HasPayload m.heap x
  same : x.point=old.point
  handle : m.regs 0=.ptr (locate es old.point)
  arg : m.regs 1=.ptr x.addr

theorem Context.execute {s m I dir l r A B es d old x} (ctx : Context s m I dir l r A B es d old x) :
    let a := locate es old.point
    let o := opposite d A B old
    ∃ b n c, Valid m.heap a old.point b (owners d old o) ∧
      (program d).Runs m n 37 m.heap.keys.card ∧
      preferred (ownership d old x o) b=some c ∧ n.heap=finalHeap m.heap d a b old x o ∧
      Valid n.heap a old.point c.base (ownership d old x o) ∧ n.regs 0=.ptr a ∧ n.regs 2=.nil ∧ n.regs 9=m.regs 9 := by
  dsimp only
  have hp := List.mem_map_of_mem (f:=Cell.point) (side_in ctx.mem)
  obtain ⟨⟨base,v⟩,_,_,_⟩ := ctx.ready.indexed.refs _ hp
  have ha := read_live v.primary
  rw [occurrence_old ctx.ready ctx.mem] at v
  have hist := (extend_patch ctx.oldHeap).valid v (by simp)
  have sep := ctx.ready.indexed.separate _ hp
  have no (y : Cell) (hy : y∈A++B) : y.addr≠x.addr := fun eq => ctx.fresh (eq ▸ read_live (payload_old ctx.ready hy).1)
  have diff (y : Cell) (hy : y∈A++B) : y.addr≠locate es old.point := fun eq => sep (eq ▸ List.mem_map_of_mem (f:=Cell.addr) hy)
  have oldMem := side_in ctx.mem
  obtain ⟨n,c,run_,rest⟩ := run d m _ base old x _ hist ctx.packet ctx.same
    ⟨(diff _ oldMem).symm,fun eq => ctx.fresh (eq ▸ ha),no _ oldMem⟩
    (fun y hy => ⟨other_apart ctx.ready ctx.mem hy,no y (side_in (List.mem_of_find?_eq_some hy)),diff y (side_in (List.mem_of_find?_eq_some hy))⟩)
    ctx.handle ctx.arg
  exact ⟨base,n,c,hist,run_,rest⟩

end DCH.Merger.Physical.SharedHandle.Retained
