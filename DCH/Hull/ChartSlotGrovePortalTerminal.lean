module

public import DCH.Hull.ChartSlotGrovePortalAbove
import Mathlib.Tactic

/-! All terminal paths now come from the accepted call. They depend only on the child heap, the pair and the call's new allocations. -/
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
theorem Second.upper_later (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) :
    Paths N root (P++Upper.above zs++Q) := by
  intro v hv
  have at_ := snd.links outside src pt
  have current := at_ v hv
  obtain ⟨h,hh,point,link⟩ := current.down
  obtain ⟨n,path⟩ := snd.lower_later outside frame src lhs rhs single pt h hh
  have same : h.base=v.base := (ok.body.handles _ hh).trans
    ((congrArg d.base point).trans current.base.symm)
  rw [same] at path
  have visible : v.point∈(Upper.side (if side then S else T)).visible := by
    rw [Upper.visible,←(snd.hull outside src pt).points]
    exact List.mem_map_of_mem hv
  obtain ⟨dir,edge⟩ := snd.upperDir outside
  have name := published (snd.updated outside src pt).1 dir visible current.handle
  have bound := snd.upper_slot outside src pt hv
  have node_ : Needed fork root := Needed.old (fork.header List.mem_cons_self)
  have inside : ∀i∈Upper.scope root (P++Upper.above zs++Q),Needed fork i := by
    intro i hi
    rcases List.mem_cons.mp hi with eq|mem
    · exact eq.symm ▸ node_
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact (snd.upper_slot outside src pt hc).1
  have levels := frame.localLevel (Grove.Prepare.overLevel snd.body.counted
    (fun _ hv => (at_ _ hv).parent)) inside
  obtain ⟨here,top⟩ := levels.2 _ hv
  exact ⟨n+1,.push here top (frame.field bound.1 link)
    (kept_portal (w:=v) (side:=false) frame name edge node_ bound.1 bound.2) path⟩

include frame in
theorem Trace.later {s : Descent.Machine} (path : Trace fork x p side outside s b W)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (single : (if side then T else S)={p}) (pt : x.point=p) {Y : List Cell} (th : Thread W root Y) :
    Grove.Prepare.Reachable d N root Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := path.records
  rw [←Grove.Prepare.Operand.Index.same_cells snd.body.counted.chain th]
  intro v hv
  rw [←(snd.hull outside src pt).handles _ hv]
  exact snd.upper_later outside frame src lhs rhs single pt _ hv

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
