module

public import DCH.Hull.ChartSlotSoloTopLegal
import Mathlib.Tactic

/-! The issued upper operation finishes with a standard creation-ready merger and a valid point reader. Every surviving upper address still has the same name. -/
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
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}

theorem Second.safe (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) :
    let c := fork.fork.upperCache
    Upper.Protected fork.fork.topDir c.l c.r (P++x::Q) c.entries xs := by
  let c := fork.fork.upperCache
  have cache (i) (hi : i∈[fork.fork.topDir,c.l,c.r]) : i∈c.rows :=
    List.mem_append_left _ (List.mem_append_left _ hi)
  constructor
  · intro i private_ slot
    have inside : i∈fork.fork.upperCache.rows := by
      rcases List.mem_cons.mp private_ with eq|mem
      · exact cache _ (.tail _ (.tail _ (List.mem_cons.mpr (.inl eq))))
      exact List.mem_append_right _ mem
    apply fork.fork.cacheApart (List.mem_append_right _ inside)
    rw [List.map_append,snd.active];exact List.mem_append_right _ slot
  obtain ⟨hull,_⟩ := peer src side
  intro v hv base
  have mem : v∈pre++xs++post := List.mem_append_left _ (List.mem_append_right _ hv)
  have point : v.point∈(Wire.pair A B (!side)).map Cell.point := by
    rw [hull.points,←ok.body.points];exact List.mem_map_of_mem mem
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp point
  have addr := (hull.handles w hw).trans ((congrArg d.base eq).trans (ok.body.handles v mem).symm)
  obtain ⟨row,hit,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hw).2
  exact fork.fresh_ _ (fork.private_ (List.mem_append_right _ (cache _ base))) (addr ▸ Finmap.mem_of_lookup_eq_some hit)

def Updated (fork : Mounted H K d S T A B l r child leaf root) (W : Rows 9) (D : Finset Point)
    (X : List Cell) (es : List Item) :=
  let c := fork.fork.upperCache
  Upper.State W c.retained.regs D fork.fork.topDir c.l c.r X es ∧
    (table W es).Valid (Upper.side D) ∧
    (∀v∈(Upper.side (S∪T)).visible,v∈(Upper.side D).visible → locate es v=locate c.entries v)

theorem Second.updated (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (pt : x.point=p) :
    let X := L++Upper.aside zs++R
    Updated fork W (if side then S else T) X (X.map (Upper.item W)) := by
  have old := snd.former outside
  have safe := snd.safe outside src
  have state := (snd.body.index old safe (snd.order outside pt).1).compile
  have gone : z.point∉UpperChain (if side then S else T) := by
    rw [snd.pivot];exact fun h => outside (upperVertices_subset _ (mem_upperChain.mp h))
  exact ⟨state,valid state,snd.body.stable old safe state gone⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
