module

public import DCH.Merger.Machine.ScanPivotNativeLaunch
import Mathlib.Tactic

/-! Resident source rows, ordered public links and incoming bridges survive adding the caller-owned output packet. Dereferencing the returned addresses follows the public handle and caller base. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc : Point → ℕ} {left arc right : List Point}

structure Resident (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (loc : Point → ℕ) (h : Storage) : Prop where
  index : ∃reg,Indexed ⟨reg,h⟩ I dir l r A B loc
  bases : BasesFrom D A B
  neighbors : Doubly h (I.visible.map loc)
  bridges : Incoming h I loc

def peek (h : Storage) : ℕ → Option Point :=
  SharedHandle.Creation.program.read ⟨SharedHandle.Creation.program.createLabel,fun _ => .nil,h⟩

def publicTable (loc : Point → ℕ) (h : Storage) : LocatorTable := ⟨loc,peek h⟩

variable (house : Resident D dir l r A B I loc h)
include house

theorem Resident.expose : ∃reg es,Ready ⟨reg,h⟩ I dir l r A B es ∧
    ∀p∈(A++B).map Cell.point,locate es p=loc p := by
  obtain ⟨reg,index⟩ := house.index
  exact ⟨reg,index.table⟩

theorem Resident.image : PaperReplace.EntryImage h I loc (fun d => if d then B else A) := by
  obtain ⟨reg,index⟩ := house.index
  exact PaperReplace.indexed_image index house.neighbors house.bridges

theorem Resident.extended (ext : Extends h k) : Resident D dir l r A B I loc k := by
  obtain ⟨reg,v⟩ := house.index
  have pending : Staged ⟨reg,h⟩ I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have s' := pending.extends ext
  have links {f : Fin 9} {as_ : List ℕ} {b : Word} (x : Links h f as_ b) : Links k f as_ b := by
    induction as_ with
    | nil => trivial
    | cons i is ih => exact ⟨Extends.read ext x.1,ih x.2⟩
  exact ⟨⟨reg,s'.legal,s'.roots,s'.directory,s'.left,s'.right,s'.shells,s'.reserved,s'.unique,s'.separate,
    s'.privateHeaders,s'.refs⟩,house.bases,⟨links house.neighbors.forward,links house.neighbors.backward⟩,
    incoming_copy house.bridges (fun _ _ _ => Extends.read ext)⟩

theorem Resident.point (mem : p∈I.visible) :
    FingerTree.Code.read h (loc p) 0=some (.ptr (D.base p)) ∧
      ∃row,h.lookup (D.base p)=some row ∧ row 0=.scalar p.1 ∧ row 1=.scalar p.2 := by
  obtain ⟨reg,es,ready,agree⟩ := house.expose
  obtain ⟨g,hp⟩ := Retained.visible_owned I mem
  obtain ⟨v,hv,rfl⟩ := ready.find hp
  obtain ⟨e,he,_,pt,id⟩ := ready.members hv
  obtain ⟨base,hand⟩ := (ready.refs e he).1
  obtain ⟨owner,q,oc,stored⟩ := hand.owned
  have member : q∈if owner then B else A := by rw [←ready.side]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩
  have eq : q.point=v.point := (hand.rows owner q oc).1.trans pt.symm
  have baseEq : D.base v.point=q.base := by
    rw [←eq];exact (house.bases q (Retained.side_in (d:=owner) member)).symm
  rw [←agree _ (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in (d:=g) hv)),id,baseEq]
  have field := hand.primary
  rw [←stored] at field
  obtain ⟨row,lk,x,y⟩ := (hand.rows owner q oc).2.2
  exact ⟨field,row,lk,eq ▸ x,eq ▸ y⟩

theorem Resident.valid : (publicTable loc h).Valid I := by
  intro p hp
  obtain ⟨primary,row,lk,x,y⟩ := house.point hp
  obtain ⟨record,at_,handle⟩ := fetch primary
  change peek h (loc p)=some p
  simp [peek,Program.read,Program.baseOf,Program.pointAt,
    show SharedHandle.Creation.program.field 0=(0 : Fin 9) from rfl,
    show SharedHandle.Creation.program.field 1=(1 : Fin 9) from rfl,at_,handle,lk,x,y]

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
