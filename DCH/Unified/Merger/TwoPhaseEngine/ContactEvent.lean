module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactIssue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open CertRefine GuardWindowBridge Schedule MergerBands
variable {events : List Event} {search : Update.Query}

structure Issued (s t : State) (east : Bool) (q : Exact.Query)
    (events : List Event) (a : Event) : Prop where
  src : a.row 0 = .ptr (firstNode east q).node
  dst : a.row 1 = .ptr (lastNode east q).node
  sep : a.row 2 = .ptr a.query.sep
  fenceL : a.row 8 = .ptr (firstNode east q).node
  fenceR : a.row 9 = .ptr (lastNode east q).node
  symbolic : a.query.z = separator q
  valid : SymbolicBridgeSearch.SymSepRow t.heap a.query.sep a.query.z
  fields : ∀ i : Fin 10, 3 ≤ i.val → i.val < 8 → a.row i = saved s (Emit.source i)
  next : saved t (Emit.source 3) = headE (a::events)
  frame : Seed.Contains s.heap t.heap
  exact : t.heap = (s.heap.insert a.query.sep (divider q)).insert a.slot a.row
  log : Log t.heap (a::events)
  fresh : a.query.sep ∉ s.heap ∧ a.slot ∉ s.heap.insert a.query.sep (divider q)
  prior : ∀ i, i ≠ Emit.source 0 → i ≠ Emit.source 1 → i ≠ Emit.source 2 →
    i ≠ Emit.source 3 → i ≠ Emit.source 8 → i ≠ Emit.source 9 → saved t i = saved s i

theorem issue_runs (search : Update.Query) (log : Log s.heap events)
    (head : saved s (Emit.source 3) = headE events) (ready : q.ready f)
    (inc : Seed.Contains f s.heap) (data : portData s q) (a : Node f (firstNode east q))
    (b : Node f (lastNode east q)) :
    ∃ t, (issue east).Runs s t 77 (s.size+2) ∧ Hardware.Audited (issue east) s t 77 (s.size+2) ∧
      Issued s t east q events (event s east q search) := by
  have one := stage_runs data (a.mono inc) (b.mono inc)
  let u := staged s east q
  let x := event s east q search
  obtain ⟨src,dst,sep,f8,f9,fields⟩ := event_fields s east q search
  have next : x.row 3 = headE events := (fields 3 (by decide) (by decide)).trans head
  have old := log.mono (staged.keep s east q)
  have fresh : ∀ v ∈ events, x.row 2 ≠ v.row 2 := by
    intro v m eq
    obtain ⟨i,ptr,live⟩ := log.dividers _ m
    have same : sepAddr s = i := Word.ptr.inj (sep.symm.trans (eq.trans ptr))
    exact (show sepAddr s ∉ s.heap from FingerTree24Mut.fresh_notMem_heap _) (same.symm ▸ live)
  obtain ⟨t,two,bank,out⟩ := record_runs (request s q search) old next fresh
  have free : x.slot ∉ u.heap := FingerTree24Mut.fresh_notMem_heap _
  have sub : Seed.Contains u.heap t.heap := by rw [out];exact Divide.include_insert free _
  have keep : Seed.Contains s.heap t.heap := fun _ _ lk => sub _ _ (staged.keep s east q _ _ lk)
  have run : (issue east).Runs s t 77 (s.size+2) :=
    (Routine.seq_runs _ one two).mono le_rfl (max_le (by omega) (by rw [staged.size]))
  refine ⟨_,run,Hardware.audited run,src,dst,sep,f8,f9,rfl,?_,fields,?_,keep,out,?_,⟨FingerTree24Mut.fresh_notMem_heap _,free⟩,?_⟩
  · exact separator_row ready (fun _ _ lk => keep _ _ (inc _ _ lk)) (sub _ _ (Finmap.lookup_insert _))
  · rw [bank,Function.update_self];rfl
  · rw [out]
    exact old.cons free next ⟨_,sep,Finmap.mem_insert.mpr (.inl rfl)⟩
  intro i i0 i1 i2 i3 i8 i9
  rw [bank,Function.update_of_ne i3]
  exact (staged.fields s east q).2.2.2.2.2 _ i0 i1 i2 i8 i9

end DCH.Unified.Merger.TwoPhaseEngine.Contact
