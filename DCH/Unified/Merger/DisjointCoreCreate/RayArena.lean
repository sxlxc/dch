module
public import DCH.Unified.Merger.DisjointCoreCreate.RayStorage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate MergerInit
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
structure Payload (C : Caches) (h g : Rows 10) (m : Marker) (i : ℕ) : Prop where
  row : ∃ r, g.lookup i = some r ∧ column h (r 3) m.origin ∧
    column h (r 0) m.left ∧ column h (r 1) m.right ∧ Saved C h (r 3) m

structure Data (C : Caches) (f h : Rows 10) (s : Mem) (ms : List Marker) : Prop where
  cols : ∃ a, h = a ∪ f ∧ a.Disjoint f ∧ Selection.ListHeap 9 a (s.reg 9)
  stack : ∃ g ids, s.heap = g ∪ h ∧ g.Disjoint h ∧ g.keys = ids.toFinset ∧
    ids.Nodup ∧ Spine 2 g (s.reg 10) ids ∧ List.Forall₂ (Payload C h g) ms ids

variable {C : Caches} {f h g k : Rows 10} {s u : Mem} {ms : List Marker}

theorem Data.inc (a : Data C f h s ms) : HeapSub h s.heap := by
  obtain ⟨_,_,e,d,_⟩ := a.stack
  rw [e];exact fun _ _ => under d

theorem Data.base (a : Data C f h s ms) : HeapSub f h := by
  obtain ⟨_,rfl,d,_⟩ := a.cols
  exact fun _ _ => under d

theorem Data.keep (a : Data C f h s ms) (eq : u.heap = s.heap)
    (x : u.reg 9 = s.reg 9) (y : u.reg 10 = s.reg 10) : Data C f h u ms := by
  obtain ⟨g,ids,e,d,l,n,p,t⟩ := a.stack
  exact ⟨by rw [x];exact a.cols,g,ids,eq.trans e,d,l,n,by rw [y];exact p,t⟩

theorem Payload.lift {m i} (a : Payload C h g m i) (inc : HeapSub h k) {v : Rows 10}
    (save : ∀ r, g.lookup i = some r →
      ∃ z, v.lookup i = some z ∧ ∀ j : Fin 10, j ≠ 2 → z j = r j) : Payload C k v m i := by
  obtain ⟨r,l,b,c,d,y⟩ := a.row
  obtain ⟨z,eq,rd⟩ := save r l
  exact ⟨z,eq,by rw [rd 3 (by decide)];exact Selection.col_mono b inc,
    by rw [rd 0 (by decide)];exact Selection.col_mono c inc,
    by rw [rd 1 (by decide)];exact Selection.col_mono d inc,by rw [rd 3 (by decide)];exact y.mono inc⟩

theorem Data.alloc (a : Data C f h s ms) {i : ℕ} {r : Row} (new : i ∉ s.heap)
    (link : r 9 = s.reg 9) (heap : u.heap = s.heap.insert i r)
    (x : u.reg 9 = .ptr i) (y : u.reg 10 = s.reg 10) :
    Data C f (h.insert i r) u ms ∧ HeapSub h (h.insert i r) := by
  obtain ⟨g,ids,e,d,l,n,p,t⟩ := a.stack
  obtain ⟨b,be,bd,bl⟩ := a.cols
  rw [e,Finmap.mem_union,not_or] at new
  have fresh := new.2
  rw [be,Finmap.mem_union,not_or] at fresh
  have inc : HeapSub h (h.insert i r) := Selection.grow new.2
  have dis := rows_disjoint_insert_left (row:=r) (rows_disjoint_comm d) new.1
  refine ⟨⟨⟨b.insert i r,by rw [be,rows_insert_union fresh.2],
    rows_disjoint_insert_left bd fresh.2,by rw [x];exact bl.push fresh.1 link⟩,
    g,ids,?_,rows_disjoint_comm dis,l,n,by rw [y];exact p,?_⟩,inc⟩
  · rw [heap,e,rows_union_comm d,rows_insert_union new.1,rows_union_comm dis]
  exact t.imp (fun _ _ a => a.lift inc (fun _ lk => ⟨_,lk,fun _ _ => rfl⟩))

theorem Data.push (a : Data C f h s ms) {i : ℕ} {r : Row} (new : i ∉ s.heap)
    (link : r 2 = s.reg 10) (heap : u.heap = s.heap.insert i r)
    (x : u.reg 9 = s.reg 9) (y : u.reg 10 = .ptr i) {m : Marker}
    (o : column h (r 3) m.origin) (l : column h (r 0) m.left) (z : column h (r 1) m.right)
    (y₀ : Saved C h (r 3) m) :
    Data C f h u (m::ms) := by
  obtain ⟨g,ids,e,d,k,n,p,t⟩ := a.stack
  rw [e,Finmap.mem_union,not_or] at new
  have fresh : i ∉ ids := by rw [← List.mem_toFinset,← k];exact new.1
  refine ⟨by rw [x];exact a.cols,g.insert i r,i::ids,by rw [heap,e,rows_insert_union new.2],
    rows_disjoint_insert_left d new.2,by rw [keys_insert_eq,k,List.toFinset_cons],
    List.nodup_cons.mpr ⟨fresh,n⟩,⟨y,r,Finmap.lookup_insert _,?_⟩,
    .cons ⟨r,Finmap.lookup_insert _,o,l,z,y₀⟩ ?_⟩
  · rw [link];exact p.mono fun _ m => Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ m))
  exact t.imp (fun _ _ a => a.lift (fun _ _ => id) (fun _ lk =>
    ⟨_,Selection.grow new.1 _ _ lk,fun _ _ => rfl⟩))

theorem payload_stream {w : Word} {ids : List ℕ} (path : Spine 2 g w ids)
    (rows : List.Forall₂ (Payload C h g) ms ids) (a : HeapSub h k) (b : HeapSub g k) :
    Stream C k w ms := by
  induction rows generalizing w with
  | nil => change w = .nil at path;rw [path];exact .nil
  | cons pt _ ih =>
    obtain ⟨rfl,v,lk,tail⟩ := path
    obtain ⟨r,l,x,y,z,sv⟩ := pt.row
    obtain rfl := Option.some.inj (lk.symm.trans l)
    exact .cons (b _ _ lk) (Selection.col_mono x a) (Selection.col_mono y a)
      (Selection.col_mono z a) (sv.mono a) (ih tail)

end DCH.Unified.Merger.MergerInit.Retain
