module

public import DCH.Hull.ChartSlotGrovePortalBottom
import Mathlib.Tactic

/-! Re-establish the first vertical step in the heap seen by the final caller. -/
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
theorem Second.lower_later (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Paths N child (pre++xs++post) := by
  intro v hv
  let q := model res.issued outside
  have current := snd.below outside hv
  obtain ⟨h,hh,point,link⟩ := snd.recover outside src single pt hv
  obtain ⟨n,path⟩ := snd.sibling_later outside frame src lhs rhs pt h hh
  have same : h.base=v.base := ((peer src side).1.handles _ hh).trans
    ((congrArg d.base point).trans current.stable.symm)
  rw [same] at path
  have visible : v.point∈q.output.visible := by
    rw [q.shown]
    change v.point∈UpperChain (if side then S else T)
    rw [←ok.body.points];exact List.mem_map_of_mem hv
  have loc : FingerTree.Code.read W v.addr 3=some (.ptr (locate q.survivors v.point)) := by
    rw [Model.stable (initial res.issued outside) (q.shown ▸ visible)]
    exact current.handle
  have name := published (snd.carry outside) (snd.lowerDir outside) visible loc
  have inside := lower_scope outside ok
  have levels := frame.localLevel (Grove.Prepare.overLevel (snd.lower outside)
    (fun _ h => (snd.below outside h).parent)) inside
  have slot := inside v.addr (.tail _ (List.mem_map_of_mem hv))
  have jump := kept_portal (w:=v) (side:=!side) frame name (snd.edge outside src pt)
    (inside _ List.mem_cons_self) slot (snd.lower_name outside visible)
  obtain ⟨here,top⟩ := levels.2 _ hv
  exact ⟨n+1,.push here top (frame.field slot link) jump path⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
