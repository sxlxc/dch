module

public import DCH.Merger.Machine.ScanPivotNativeMemoRepair
public import DCH.Merger.Machine.ScanPivotNativeTrimOwned
import Mathlib.Tactic

/-! Detaching a retiring handle preserves the entry representation and client packet. The updated locator table carries each surviving pair through the splice. -/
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
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f : Mate}

theorem Writes.stored (edit : Writes h k I loc) (old : Stored D dir l r A B I loc h) :
    Stored D dir l r A B I loc k := by
  obtain ⟨reg,v⟩ := old.1.index
  have pending : Staged ⟨reg,h⟩ I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have s' := PaperReplace.SourceFrame.staged pending (k:=k) edit.source
  have links {u : Fin 9} {as_ : List ℕ} {b : Word} (x : Links h u as_ b) (safe : u≠7) :
      Links k u as_ b := by
    induction as_ with
    | nil => trivial
    | cons i is ih => exact ⟨(edit.frame _ _ safe).trans x.1,ih x.2⟩
  exact ⟨⟨⟨reg,s'.legal,s'.roots,s'.directory,s'.left,s'.right,s'.shells,s'.reserved,s'.unique,s'.separate,
    s'.privateHeaders,s'.refs⟩,old.1.bases,
    ⟨links old.1.neighbors.forward (by decide),links old.1.neighbors.backward (by decide)⟩,
    fun _ hv => by
      obtain ⟨z,read_,spec⟩ := old.1.bridges _ hv
      exact ⟨z,(edit.frame _ _ (by decide)).trans read_,spec⟩⟩,
    fun _ m hidden => (edit.frame _ _ (by decide)).trans (old.2 _ m hidden)⟩

theorem Writes.packet {hd : Word} (edit : Writes h k I loc) (old : Packet D h L hd) :
    Packet D k L hd := by
  obtain ⟨cells,pos,ch,pts,data⟩ := old.contents
  refine ⟨cells,pos,?_,pts,data⟩
  clear pos pts data
  induction cells with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨row,lk,base,next,⟨v,live,x,y⟩,tail⟩ := ch
    have keep (i) (u : Fin 9) (safe : u≠7) (a) (read_ : h.lookup i=some a) :
        FingerTree.Code.read k i u=some (a u) := by
      rw [edit.frame _ _ safe];simp [FingerTree.Code.read,read_]
    obtain ⟨b,ref,b0⟩ := fetch (keep c.addr 0 (by decide) _ lk)
    obtain ⟨p,pay,p0⟩ := fetch (keep c.base 0 (by decide) _ live)
    have b1 : b 1=row 1 := by simpa [FingerTree.Code.read,ref] using keep c.addr 1 (by decide) _ lk
    have p1 : p 1=v 1 := by simpa [FingerTree.Code.read,pay] using keep c.base 1 (by decide) _ live
    exact ⟨b,ref,b0.trans base,b1.trans next,⟨p,pay,p0.trans x,p1.trans y⟩,ih tail⟩

theorem stage_in (st : Staged w J dir l r A B loc seen) (hq : q∈J.points) :
    q∈(A++B).map Cell.point := by
  rw [List.map_append,st.left,st.right]
  exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)

theorem Table.after (law : Law I f) (edit : LegalReplace I d p L) (tab : Table a.heap I start (detach f p))
    (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (align : ∀q∈(A++B).map Cell.point,locate es q=start q)
    (ready : Ready a I dir l r A B es) (stable : ∀q∈I.points,loc q=start q)
    (missing : p∉(target_).points) :
    Table (withMarker w dir loc U).heap target_ loc (spliced f p L) := by
  have st := up.historical
  refine ⟨fun x hx y hy => st.unique _ (stage_in st hx) _ (stage_in st hy),?_⟩
  intro q hq
  have read_ := up.stored q hq (fun eq => missing (eq ▸ hq)) 7 (by decide)
  have same : FingerTree.Code.read (withMarker w dir loc U).heap (loc q) 7=
      FingerTree.Code.read w.heap (loc q) 7 := by simp [withMarker,set_read (key st)]
  rw [same,read_]
  by_cases inserted : q∈L
  · simp [spliced,inserted,Publish.encode]
  have prior := was hq inserted
  have mid := law.detach (upperVertices_subset _ (mem_upperChain.mp edit.exposed))
  simp only [inserted,↓reduceIte,align _ (points_of_ready ready prior),tab.row _ prior,spliced]
  cases eq : detach f p q with
  | none => rfl
  | some x => simp [Publish.encode,stable _ (mid.close _ prior _ eq).1]

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
