module

public import DCH.Merger.Machine.ScanPivotNativeGuards
import Mathlib.Tactic

/-! Only rows belonging to this merger can change, and exactly two records retire. -/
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


def owned (dir l r : ℕ) (A B : List Cell) (es : List Item) :=
  [dir,l,r]++addresses A B++es.map Item.addr

theorem Saved.frame (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w) (live : i∈a.heap.keys)
    (away : i∉owned dir l r A B es) : w.heap.lookup i=a.heap.lookup i := by
  have src := st.model.input.ready
  have skip := outside_packet (data:=st.model.input) live
  have headers_ : i∉[dir,l,r] := fun hi =>
    away (List.mem_append_left _ (List.mem_append_left _ hi))
  have exclude : i∉es.map Item.addr := fun hi => away (List.mem_append_right _ hi)
  have apart : i∉(pre++old::post).map Cell.addr := by
    rw [←st.model.split]
    intro hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact away (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in hq))))
  have other := untouched_handle (data:=st.model.input) live (fun _ _ z eq same => by
    obtain ⟨_,j,hj,id,_⟩ := src.opposite_location eq
    exact exclude ((id.trans same.symm) ▸ List.mem_map_of_mem (f:=Item.addr) hj))
  have diff : i≠headers l r d := fun eq =>
    headers_ (by cases d <;> simp [eq,headers])
  have out : i∉localAddrs (headers l r d) pre post xs := by
    simp only [localAddrs,List.map_append,List.mem_cons,List.mem_append]
    rintro (eq|((left|right)|fresh))
    · exact diff eq
    · exact apart (by simp [left])
    · exact apart (by simp [right])
    · exact skip fresh
  have old_ : i≠old.addr := fun eq => apart (by simp [eq])
  have handle_ : i≠(pivot) := by
    obtain ⟨e,he,_,_,at_⟩ := src.members (d:=d) st.was
    rw [at_]
    exact fun eq => exclude (eq ▸ List.mem_map_of_mem (f:=Item.addr) he)
  rw [ret.erased,kept,Finmap.lookup_erase_ne handle_,Finmap.lookup_erase_ne old_]
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have fields (f : Fin 9) : FingerTree.Code.read v.heap i f=some (row f) := by
    rw [st.splice.field _ _ (.inl out) (.inl skip) (.inl diff)]
    apply st.model.run.fields _ _ _ skip other (.inl (fun eq => headers_ (by simp [eq])))
    exact Extends.read st.model.input.ext (by simp [FingerTree.Code.read,lk])
  obtain ⟨row',lk'⟩ := Option.isSome_iff_exists.mp
    (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (Retained.read_live (fields 0))))
  rw [lk,lk']
  congr 1
  funext f
  simpa [FingerTree.Code.read,lk'] using fields f

theorem Saved.count (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w) : w.heap.keys.card+2=v.heap.keys.card := by
  have mem := Retained.side_in st.was
  have sep : (pivot)≠old.addr := fun e =>
    st.model.input.ready.indexed.separate _ (List.mem_map_of_mem (f:=Cell.point) mem)
      (e ▸ List.mem_map_of_mem (f:=Cell.addr) mem)
  have first := Retained.read_live (st.original mem).1
  have second := Retained.read_live st.field_old.choose_spec.primary
  rw [ret.erased,kept,Finmap.keys_erase,Finmap.keys_erase,show (2:ℕ)=1+1 from rfl,←Nat.add_assoc,
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨sep,second⟩),Finset.card_erase_add_one first]

end DCH.JoinDelete.Physical.ForkPath.Borrowed
