module

public import DCH.Merger.Machine.RetainedOwnership
import Mathlib.Tactic

/-! Both directed source threads, all handles, and the directory remain
ready for the next public operation after a retained replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

theorem links_transfer {h k : Storage} {f xs w} (src : Links h f xs w)
    (keep : ∀ i∈xs, ∀ z, FingerTree.Code.read h i f=some z → FingerTree.Code.read k i f=some z) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons i xs ih => exact ⟨keep i List.mem_cons_self _ src.1,ih src.2 (fun j hj => keep j (.tail _ hj))⟩

variable {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {old x : Cell} {b : ℕ} {c : Cell}
variable (st : Done s m n I dir l r A B es d old x b c)
include st

theorem Done.header_read {i : ℕ} (hi : i∈[dir,l,r]) {f : Fin 9} {v : Word} (nz : f≠0) (h : FingerTree.Code.read s.heap i f=some v) :
    FingerTree.Code.read n.heap i f=some v := by
  have br : i≠old.base := fun eq => st.ready.reserved hi (List.mem_append_right _ (eq ▸ List.mem_map_of_mem (f:=Cell.base) (side_in st.mem)))
  exact st.read h (.inr br) (.inr nz) (.inr nz)

theorem Done.thread (t : Bool) : Thread n.heap (headers l r t) ((cells t A B).map (change old x)) := by
  have src : Thread s.heap (headers l r t) (cells t A B) := by cases t <;> first | exact st.ready.roots.leftSource | exact st.ready.roots.rightSource
  have root : headers l r t∈[dir,l,r] := by cases t <;> simp [headers]
  have keep (f : Fin 9) (nz : f≠0) (i : ℕ) (hi : i=headers l r t ∨ i∈(cells t A B).map Cell.addr) (w : Word)
      (rd : FingerTree.Code.read s.heap i f=some w) : FingerTree.Code.read n.heap i f=some w := by
    rcases hi with rfl|hi
    · exact st.header_read root nz rd
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact st.source_read (side_in hv) nz rd
  have forward := links_transfer src.forward (fun i hi => keep 1 (by decide) i (List.mem_cons.mp hi))
  have backward := links_transfer src.backward (fun i hi => keep 8 (by decide) i (by simpa only [List.mem_cons,List.mem_reverse] using hi))
  have f : Links n.heap 1 (headers l r t::((cells t A B).map (change old x)).map Cell.addr) .nil := by simpa only [addrs_map] using forward
  refine ⟨f,by simpa only [addrs_map] using backward,by simpa only [addrs_map] using src.unique,build_chain _ f.2 ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨⟨_,v⟩,_⟩ := st.refs (List.mem_map_of_mem (f:=Cell.point) (side_in hz))
  apply (v.rows t _ _).2
  rw [occ_map,occurrence_side,partner_eq (st.ready.order t) hz];rfl

theorem Done.indexed (root : n.regs 9=.ptr dir) (base : x.base∉[dir,l,r]) :
    Indexed n I dir l r (A.map (change old x)) (B.map (change old x)) (locate es) := by
  let tr := change old x
  have vals : ((A.map tr++B.map tr).map Cell.point)=(A++B).map Cell.point := by rw [←List.map_append];exact points_map ..
  have addrs : addresses (A.map tr) (B.map tr)=addresses A B := by unfold addresses;rw [←List.map_append];exact addrs_map ..
  have hdir : Directory n.heap dir (headers l r) := ⟨fun t => st.header_read (by simp) (by cases t <;> decide) (st.ready.directory.header t),
    fun t => st.header_read (by cases t <;> simp [headers]) (by decide) (st.ready.directory.parent t)⟩
  refine ⟨st.ready.legal,⟨root,hdir.header false,hdir.header true,st.thread false,st.thread true⟩,hdir,
    (points_map ..).trans st.ready.left,(points_map ..).trans st.ready.right,addrs ▸ st.ready.shells,?_,
    vals ▸ st.ready.indexed.uniqueHandle,?_,vals ▸ st.ready.indexed.privateHeaders,fun _ hp => st.refs (vals ▸ hp)⟩
  · intro i hi covered
    rcases List.mem_append.mp covered with shell|owned
    · exact st.ready.reserved hi (List.mem_append_left _ (addrs ▸ shell))
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp owned
      rw [←List.map_append] at hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      by_cases same : z.addr=old.addr
      · exact base (by simpa [change,Rebase.withBase,same] using hi)
      · have prev := st.ready.reserved (a:=z.base) (by simpa [change,same] using hi)
        exact prev (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.base) hz))
  · intro p hp; rw [addrs]; exact st.ready.indexed.separate _ (vals ▸ hp)

end DCH.Merger.Physical.SharedHandle.Retained
