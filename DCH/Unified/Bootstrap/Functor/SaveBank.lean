module

public import DCH.Unified.Bootstrap.Functor.SaveHeader
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open PrimaryRBTree

def saveBank (J : PhysJoinDelete M) (S : PhysSecondary hp X) (inc : ℕ) : Code J S :=
  RegisterMap.program (.seq (rTmp 2) ((putRoots inc).code (rTmp 2)) (spill 2)) (low J S)

variable {row : Fin 12 → Word} {a r n : ℕ} {cab frame : Rows 12} {ids : List ℕ}
  {bank : Fin 16 → Word}

theorem spill_exact (s : PointerMachine.Store (Cabinet.R 2) 12)
    (addr : s.reg (rHdr 2) = .ptr a)
    (heap : s.heap = cab ∪ frame) (sep : cab.Disjoint frame)
    (read : frame.lookup a = some row)
    (chain : ChainAt (B := 2) cab (row 1) ids bank)
    (keys : cab.keys = ids.toFinset) (nd : ids.Nodup)
    (args : ∀ k, s.reg (rBank 2 k) = x.bank k) :
    ∃ t c, (spill 2).Runs s t (spillTime 2) (s.size + 2) ∧
      t.heap = c ∪ frame ∧ c.Disjoint frame ∧
      c.keys = ids.toFinset ∧ ChainAt c (row 1) ids x.bank ∧
      t.reg (rNode 2) = s.reg (rNode 2) := by
  have hit : s.heap.lookup a = some row := by
    rw [heap, Finmap.lookup_union_right (fun h => sep _ h (Finmap.mem_of_lookup_eq_some read)), read]
  have path : ChainAt (B := 2) s.heap (row 1) ids bank := by
    apply chain.mono
    intro i hi
    rw [heap, Finmap.lookup_union_left (Finmap.mem_keys.mp (chain.live i hi))]
  obtain ⟨t, go, eq, outside, post, _, keep⟩ :=
    spill_runs_chain 2 s (by decide) addr hit path nd
  rw [funext args] at post
  have sub : cab.keys ⊆ t.heap.keys := by rw [eq, heap, Finmap.keys_union]; exact Finset.subset_union_left
  have same (i) (hi : i ∉ cab.keys) : t.heap.lookup i = frame.lookup i := by
    rw [outside i (fun h => hi (keys.symm ▸ List.mem_toFinset.mpr h)), heap,
      Finmap.lookup_union_right (mt Finmap.mem_keys.mpr hi)]
  obtain ⟨out, dis, footprint⟩ := restrictRows_partition sub (rows_disjoint_iff_keys.mp sep) same
  refine ⟨t, _, go, out, dis, footprint.trans keys, post.mono ?_, keep _ (by decide) (by decide)⟩
  intro i hi
  simp [keys, hi]

theorem saveBank_runs (inc : ℕ) (s : Mem J S)
    (heap : s.heap = cab ∪ frame.insert a row) (sep : cab.Disjoint (frame.insert a row))
    (addr : s.reg (header J S) = .ptr a) (hist : row 4 = .scalar n)
    (chain : ChainAt (B := 2) cab (row 1) ids bank)
    (keys : cab.keys = ids.toFinset) (nd : ids.Nodup)
    (args : ∀ k, s.reg (saved J S k) = x.bank k) :
    ∃ t c, (saveBank J S inc).Runs s t 82 (s.size + 2) ∧
      t.heap = c ∪ frame.insert a (rootsRow x row (n+inc)) ∧
      c.Disjoint (frame.insert a (rootsRow x row (n+inc))) ∧
      c.keys = ids.toFinset ∧ ChainAt c (row 1) ids x.bank ∧
      t.reg (low J S (rNode 2)) = s.reg (low J S (rNode 2)) := by
  have miss : a ∉ cab := fun h => sep a h (Finmap.mem_insert.mpr (.inl rfl))
  have rd : s.heap.lookup a = some row := by rw [heap, Finmap.lookup_union_right miss, Finmap.lookup_insert]
  obtain ⟨v, first, out, hd, ptr, words⟩ :=
    putRoots_runs inc (RegisterMap.gather (low J S) s) addr rd hist args
  have cf : cab.Disjoint frame := fun i h k => sep i h (Finmap.mem_insert.mpr (.inr k))
  change v.heap = s.heap.insert a _ at out
  rw [heap, ← insert_right cf miss, Finmap.insert_insert, insert_right cf miss] at out
  have dis := rows_disjoint_comm (rows_disjoint_insert_left (row := rootsRow x row (n+inc))
    (rows_disjoint_comm cf) miss)
  obtain ⟨z, c, last, hz, dc, domain, path, keep⟩ :=
    spill_exact v hd out dis (Finmap.lookup_insert _) (by simpa [rootsRow] using chain) keys nd words
  have run := Routine.seq_runs (rTmp 2) first last
  obtain ⟨t, go, eq, regs, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) s run
  refine ⟨t, c, go.mono (by decide) ?_, eq.trans hz, dc, domain,
    by simpa [rootsRow] using path, (regs _).trans (keep.trans ptr)⟩
  have size : v.size ≤ s.size := first.output_size
  change max s.size (v.size+2) ≤ _
  omega

end DCH.Unified.Bootstrap.Functor
