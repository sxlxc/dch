module

public import DCH.Merger.Machine.ExclusiveRemoval
public import DCH.Merger.Machine.RemovalPrimary
import Mathlib.Tactic

/-! The same execution of a direct source removal preserves public guard
links and complete foreign records allocated by the preceding capture. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)

private theorem off_packet {src : Cell→Option Old} {ys : List Cell} {i}
    (free : i∉ys.map Cell.addr) (unshared : ∀q∈ys,src q=none) : i∉touched src ys := by
  intro hit
  obtain ⟨q,hq,inc⟩ := List.mem_flatMap.mp hit
  have eq : i=q.addr := by simpa [writes,unshared q hq] using inc
  exact free (eq ▸ List.mem_map_of_mem (f:=Cell.addr) hq)

include st

theorem Transition.outside_writes {i : ℕ} (packet : i∉xs.map Cell.addr)
    (handles : ∀q∈(A++B).map Cell.point,i≠locate es q) : i∉touched st.model.src xs := by
  intro hit
  obtain ⟨q,m,write⟩ := List.mem_flatMap.mp hit
  have parts := List.mem_cons.mp write
  rcases parts with shell|attached
  · exact packet (shell ▸ List.mem_map_of_mem (f:=Cell.addr) m)
  · obtain ⟨o,h,addr⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp attached)
    obtain ⟨z,eq,id,_⟩ := oldAt_some h
    exact handles q.point (eq ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in z)) (addr.symm.trans id)

/-- Before reclamation every old public row is still intact, including
the pivot row read by inactive bridge events. -/
theorem Transition.spliced_handle {q : Point}
    (orig : q∈(A++B).map Cell.point) (f : Fin 9) :
    read v.heap (locate es q) f=read u.heap (locate es q) f := by
  let loc := locate es q
  have idx := st.model.input.ready.indexed
  have packet : loc∉xs.map Cell.addr := outside_packet (data:=st.model.input) (Retained.read_live (idx.refs _ orig).2.2.1)
  obtain ⟨nl,nr,_⟩ := idx.privateHeaders _ orig
  have hdr : loc≠headers l r d := by cases d;exact nl;exact nr
  have away : loc∉localAddrs (headers l r d) pre post xs := by
    intro hit
    rcases List.mem_cons.mp hit with h|h
    · exact hdr h
    obtain ⟨c,hc,id⟩ := List.mem_map.mp h
    rcases List.mem_append.mp hc with old_|fresh
    · have original : c∈cells d A B := by
        rw [st.model.split]
        rcases List.mem_append.mp old_ with pre|post
        · exact List.mem_append_left _ pre
        · exact List.mem_append_right _ (.tail _ post)
      exact (show loc∉addresses A B from idx.separate _ orig) (id ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in original))
    · exact packet (id ▸ List.mem_map_of_mem (f:=Cell.addr) fresh)
  exact st.splice.field _ _ (.inl away) (.inl packet) (.inl hdr)

theorem Transition.pending_auxiliary {q : Point} (orig : q∈(A++B).map Cell.point)
    (f : Fin 9) (owner : f≠side d) (flag : f≠2) :
    read v.heap (locate es q) f=read s.heap (locate es q) f := by
  have idx := st.model.input.ready.indexed
  obtain ⟨row,at_,_⟩ := fetch (idx.refs _ orig).2.2.1
  have was : read s.heap (locate es q) f=some (row f) := by simp [FingerTree.Code.read,at_]
  have packet := outside_packet (data:=st.model.input) (Retained.read_live was)
  rw [st.spliced_handle orig,was]
  exact st.model.run.auxiliary _ _ _ packet (idx.privateHeaders _ orig).2.2 owner flag (Extends.read st.model.input.ext was)

theorem Transition.pending_fields (unshared : ∀q∈xs,st.model.src q=none) {q : Point}
    (orig : q∈(A++B).map Cell.point) (f : Fin 9) :
    read v.heap (locate es q) f=read s.heap (locate es q) f := by
  obtain ⟨row,at_,_⟩ := fetch (st.model.input.ready.indexed.refs _ orig).2.2.1
  have was : read s.heap (locate es q) f=some (row f) := by simp [FingerTree.Code.read,at_]
  have packet := outside_packet (data:=st.model.input) (Retained.read_live was)
  rw [st.spliced_handle orig,was]
  exact st.model.run.fields _ _ _ packet (off_packet packet unshared) (.inl (st.model.input.ready.indexed.privateHeaders _ orig).2.2) (Extends.read st.model.input.ext was)

theorem Transition.old_fields (unshared : ∀q∈xs,st.model.src q=none)
    {q : Point} (orig : q∈(A++B).map Cell.point) (survives : q∈(st.model.A'++st.model.B').map Cell.point) (diff : q≠old.point)
    (f : Fin 9) :
    read n.heap (st.model.loc q) f=read s.heap (locate es q) f := by
  have addr := st.model.loc_old orig
  obtain ⟨⟨_,valid⟩,_,_,_⟩ := st.registered_ref survives diff
  have keep := st.hand_read survives valid.toFields f (.inl (st.hand_different survives diff))
  obtain ⟨row,at_,_⟩ := fetch (st.model.input.ready.indexed.refs _ orig).2.2.1
  have was : read s.heap (locate es q) f=some (row f) := by simp [FingerTree.Code.read,at_]
  have packet := outside_packet (data:=st.model.input) (Retained.read_live was)
  have safe : locate es q≠dir := (st.model.input.ready.indexed.privateHeaders _ orig).2.2
  rw [keep,addr,was]
  exact st.model.run.fields _ _ _ packet (off_packet packet unshared) (.inl safe) (Extends.read st.model.input.ext was)

theorem Transition.survivor_fields (unshared : ∀q∈xs,st.model.src q=none)
    {q : Point} (visible : q∈I.visible) (survives : q∈(st.model.A'++st.model.B').map Cell.point) (diff : q≠old.point)
    (f : Fin 9) : read n.heap (st.model.loc q) f=read s.heap (locate es q) f :=
  st.old_fields unshared (st.model.oldVisible visible) survives diff f

/-- Existing private certificate and navigation rows survive the full source
operation, including reclamation of the removed shell, locator, and base. -/
theorem Transition.private_read {i f w}
    (outside : i∉footprint dir l r A B es) (prior : read s.heap i f=some w) : read n.heap i f=some w := by
  have absent : i∉xs.map Cell.addr := outside_packet (data:=st.model.input) (Retained.read_live prior)
  have avoid : i≠dir ∧ i≠l ∧ i≠r ∧ i∉(A++B).map Cell.addr ∧ i∉(A++B).map Cell.base ∧ i∉es.map Item.addr := by
    simpa only [footprint,List.mem_cons,List.mem_append,not_or,and_assoc] using outside
  have cell := Retained.side_in st.was
  have shell : i≠old.addr := fun eq => avoid.2.2.2.1 (eq ▸ List.mem_map_of_mem (f:=Cell.addr) cell)
  have base : i≠old.base := fun eq => avoid.2.2.2.2.1 (eq ▸ List.mem_map_of_mem (f:=Cell.base) cell)
  obtain ⟨e,em,_,id⟩ := st.model.input.ready.item (List.mem_map_of_mem (f:=Cell.point) cell)
  have handle : i≠locate es old.point := fun eq => avoid.2.2.2.2.2 ((eq.trans id.symm) ▸ List.mem_map_of_mem (f:=Item.addr) em)
  have root : i≠headers l r d := by cases d <;> first | exact avoid.2.1 | exact avoid.2.2.1
  have apart : i∉localAddrs (headers l r d) pre post xs := by
    intro hin
    rcases List.mem_cons.mp hin with h|m
    · exact root h
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp m
    rcases List.mem_append.mp hc with existing|fresh
    · have present : c∈cells d A B := by
        rw [st.model.split];rcases List.mem_append.mp existing with hm|hm
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (.tail _ hm)
      exact avoid.2.2.2.1 (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in present))
    · exact absent (eq ▸ List.mem_map_of_mem (f:=Cell.addr) fresh)
  rw [st.heap,Retire.read_kept _ _ _ _ _ _ _ shell (.inl base) (.inl handle),
    st.splice.field _ _ (.inl apart) (.inl absent) (.inl root)]
  apply st.model.run.fields _ _ _ absent (st.outside_writes absent ?_) (.inl avoid.1) (Extends.read st.model.input.ext prior)
  intro q hq eq
  obtain ⟨z,mem,_,addr⟩ := st.model.input.ready.item hq
  exact avoid.2.2.2.2.2 ((eq.trans addr.symm) ▸ List.mem_map_of_mem (f:=Item.addr) mem)

/-- Surviving original source cells retain both navigation attachments. -/
theorem Transition.source_aux {z : Cell}
    (mem : z∈A++B) (kept : z∈st.model.A'++st.model.B') (f : Fin 9) (nav : f=6 ∨ f=7) {w}
    (prior : read s.heap z.addr f=some w) : read n.heap z.addr f=some w := by
  have src := st.prior kept
  have base := (base_not_shell (st.original (Retained.side_in st.was)).2 src).symm
  obtain ⟨shell,handle⟩ := st.cell_away kept
  have absent := outside_packet (data:=st.model.input) (Retained.read_live prior)
  have hdr : z.addr≠dir := fun eq => st.model.input.ready.reserved (by simp [eq]) (List.mem_append_left _ (List.mem_map_of_mem (f:=Cell.addr) mem))
  rw [st.heap,Retire.read_kept _ _ _ _ _ _ _ shell (.inl base) (.inl handle)]
  rcases nav with rfl|rfl
  all_goals
    rw [st.splice.field _ _ (.inr (by decide)) (.inl absent) (.inr (by decide))]
    exact st.model.run.auxiliary _ _ _ absent hdr (by cases d <;> decide) (by decide) (Extends.read st.model.input.ext prior)

theorem Transition.foreign_row (base : Storage)
    (includesOld : s.heap.keys⊆base.keys) (includesPacket : ∀i∈xs.map Cell.addr,i∈base.keys)
    {i row} (foreign : i∉base.keys) (prior : m.heap.lookup i=some row) : n.heap.lookup i=some row := by
  have oldKey (j : ℕ) (live : j∈s.heap.keys) : i≠j := fun eq => foreign (eq ▸ includesOld live)
  have sh {q : Cell} (hq : q∈A++B) : i≠q.addr :=
    oldKey _ (Retained.read_live (Retained.payload_old st.model.input.ready hq).1)
  have parent (a : ℕ) (h : a∈[dir,l,r]) := oldKey a (Retained.root_live st.model.input.ready h)
  have packet : i∉xs.map Cell.addr := fun hit => foreign (includesPacket _ hit)
  have cell := Retained.side_in st.was
  obtain ⟨_,baseAt,_,_⟩ := (Retained.payload_old st.model.input.ready cell).2
  have handle := oldKey _ (Retained.read_live (st.model.input.ready.indexed.refs old.point (List.mem_map_of_mem cell)).2.2.1)
  have root : i≠headers l r d := parent _ (by cases d <;> simp [headers])
  have outside : i∉localAddrs (headers l r d) pre post xs := by
    intro hit;rcases List.mem_cons.mp hit with eq|mem
    · exact root eq
    · obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp hz with prev|new_
      · have old_ : z∈cells d A B := by
          rw [st.model.split];rcases List.mem_append.mp prev with x|x
          · exact List.mem_append_left _ x
          · exact List.mem_append_right _ (.tail _ x)
        exact sh (Retained.side_in old_) eq.symm
      · exact packet (eq ▸ List.mem_map_of_mem (f:=Cell.addr) new_)
  have same (f : Fin 9) : read n.heap i f=some (row f) := by
    rw [st.heap,Retire.read_kept _ _ _ _ _ _ _ (sh cell) (.inl (oldKey _ (Finmap.mem_of_lookup_eq_some baseAt))) (.inl handle)]
    rw [st.splice.field _ _ (.inl outside) (.inl packet) (.inl root)]
    exact st.model.run.fields _ _ _ packet (st.outside_writes packet fun _ mem => oldKey _ (Retained.read_live (st.model.input.ready.indexed.refs _ mem).2.2.1))
      (.inl (parent dir (by simp))) (by simp [FingerTree.Code.read,prior])
  obtain ⟨out,at_,_⟩ := fetch (same 0)
  have eq : out=row := funext fun f => by simpa [FingerTree.Code.read,at_] using same f
  exact eq ▸ at_

end DCH.Merger.Physical.TwoSource
