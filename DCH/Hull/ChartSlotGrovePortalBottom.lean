module

public import DCH.Hull.ChartSlotGrovePortalBase
import Mathlib.Tactic

/-! The lower result after deleting a singleton uses surviving private names. Every new report occurrence is fresh relative to the entire entry heap. -/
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


open Grove.Prepare (Agrees)
variable {N : Rows 9}
variable (frame : Agrees (fun i => i∈W.keys ∧ Needed fork i) W N)

include frame in
theorem Second.sibling_later (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B) (pt : x.point=p) :
    Paths N (sibling side l r) (Wire.pair A B (!side)) := by
  have initial : Paths H (sibling side l r) (Wire.pair A B (!side)) := by
    cases side
    · exact rhs
    · exact lhs
  obtain ⟨hull,_⟩ := peer src side
  intro v hv
  obtain ⟨n,path⟩ := initial v hv
  refine ⟨n,snd.keeps_later outside frame path ?_⟩
  have hx : x∈fork.fork.upper := by rw [snd.active];simp
  obtain ⟨s,hit,a,b⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hv).2
  obtain ⟨w,rd,u,t⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload fork.parent.level.cells hx).2
  have old := fork.extends_ _ _ hit
  rw [fork.fork.upperHull.handles x hx,pt] at rd
  intro eq
  rw [eq,rd] at old
  cases old
  exact Wire.other_source hull outside v hv ((Prod.ext
    (Word.scalar.inj (a.symm.trans u)) (Word.scalar.inj (b.symm.trans t))).trans pt)


theorem lower_scope (ok : Resident outside res pre post xs y u M) :
    ∀i∈Upper.scope child (pre++xs++post),Needed fork i := by
  intro i hi
  rcases List.mem_cons.mp hi with eq|mem
  · exact Needed.old (fork.header (by simp [eq]))
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  rcases Grove.Prepare.old_or_report ok.split_ hv with was|new_
  · exact Needed.old (fork.lower (List.mem_map_of_mem was))
  exact Needed.extra (res.issued.same ▸ ok.fresh _ new_)

theorem Second.lower_name (snd : Second outside ok b U V W P Q L R z zs)
    {pt : Point} (seen : pt∈(model res.issued outside).output.visible) :
    Needed fork (locate (model res.issued outside).survivors pt) := by
  obtain ⟨e,he,_,eq⟩ := Wire.handle_mem (snd.carry outside)
    (upperVertices_subset _ (mem_upperChain.mp seen))
  rw [eq]
  refine Needed.old (fork.private_ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_map_of_mem (List.mem_filter.mp he).1

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
