module

public import DCH.Hull.ChartSlotGrovePortalExclusion
import Mathlib.Tactic

/-! Trace the singleton result back to its allocation sites. Later ancestors may write neither the local output nor the original child records. -/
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

def Needed (fork : Mounted H K d S T A B l r child leaf root) (i : ℕ) :=
  i∈K.keys → i∈H.keys ∨ i∈fork.issued.ownedRows

variable (frame : Agrees (fun i => i∈W.keys ∧ Needed fork i) W N)

theorem Needed.old (mem : i∈fork.issued.ownedRows) : Needed fork i :=
  fun _ => .inr mem

theorem Needed.extra (fresh : i∉K.keys) : Needed fork i :=
  fun hit => (fresh hit).elim

include frame in
theorem Second.keeps_later (snd : Second outside ok b U V W P Q L R z zs)
    {a i j k} (path : Vertical H a i j k) (ne : a≠d.base p) : Vertical N a i j k := by
  obtain ⟨v,sent⟩ := res.issued.old
  apply copy_path fork.extends_ sent _ path ne
  intro i hi f
  have live := snd.grows outside (JoinDelete.Physical.JoinFork.extends_mem fork.extends_ hi)
  exact (frame.same _ ⟨live,fun _ => .inl hi⟩ f).trans (snd.framed outside _ hi _)

include frame in
theorem kept_portal {w : Cell} {handle dir node next : ℕ} {side : Bool}
    (visible : Wire.Published W w.point node w.addr handle dir)
    (edge : Wire.word W node (if side then 4 else 3)=some (.ptr next))
    (node_ : Needed fork node) (slot : Needed fork w.addr) (name : Needed fork handle) :
    Portal N node w.addr next := by
  obtain ⟨j,base,xx,yy⟩ := visible.name
  exact ⟨handle,dir,j,w.point.1,side,frame.field slot visible.handleAt,
    frame.field node_ visible.directory,frame.field name visible.parent,
    frame.field name base,frame.coord xx yy,frame.field node_ edge⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
