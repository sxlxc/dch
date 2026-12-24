module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Run
import Mathlib.Tactic

/-! The only records lost by trimming are the discarded splitter cells.
Every such address is released during the verified machine trace. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Result
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open SplitterFast (fastSplitter)
open scoped Classical

variable {s t : State} {z y : SiteData} {l r w : Word} {v : Loc}
  {pre post : List Loc} {back : Bool} {f : Heap}
  (out : Result s t z y back pre post f l r w)

include out

theorem unchanged : y.addr = z.addr ∧ y.lo = z.lo ∧ y.hi = z.hi ∧ y.owner = z.owner ∧
    y.flags = z.flags ∧ y.polarity = z.polarity := by
  rw [out.shape]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stored : CertRefine.Seed.Contains y.storage t.heap := by
  obtain ⟨_,_,_,_,_,part⟩ := out.tree
  exact fun _ _ rd => part.read rd

theorem header : ∃ p q, t.heap.lookup y.addr = some (siteRow y p q l r w) ∧
    Opening.Represents y p q := by
  obtain ⟨p,q,n,rep,phi,part⟩ := out.tree
  rw [out.unchanged.1]
  refine ⟨p,q,(swapSplit part).read (Finmap.lookup_insert _),?_⟩
  rw [Opening.Represents,ite_eq_right (by simp [out.opened])]
  exact ⟨n,rep,phi⟩

theorem away (old : Split s.heap z.storage f) {i : ℕ} (ne : i ≠ z.addr)
    (off : i ∉ z.storage) {row : Row} (rd : s.heap.lookup i = some row) :
    t.heap.lookup i = some row := by
  obtain ⟨_,_,_,_,_,part⟩ := out.tree
  rw [old.eq,Finmap.lookup_union_right off] at rd
  exact (swapSplit part).read ((Finmap.lookup_insert_of_ne _ ne).trans rd)

theorem domain (old : Split s.heap z.storage f) (header : z.addr ∈ f) :
    t.heap.keys = (s.heap.keys \ z.storage.keys) ∪ y.storage.keys ∧
    s.heap.keys \ t.heap.keys = z.storage.keys \ y.storage.keys := by
  obtain ⟨_,_,_,_,_,part⟩ := out.tree
  have dom : t.heap.keys = y.storage.keys ∪ f.keys := by
    rw [part.eq,Finmap.keys_union]
    have same (row : Row) : (f.insert z.addr row).keys = f.keys := by
      ext i
      rw [Finmap.mem_keys,Finmap.mem_insert,Finmap.mem_keys]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ header) id,Or.inr⟩
    rw [same]
  have sep : Disjoint z.storage.keys f.keys :=
    Finset.disjoint_left.mpr fun i mi mf => old.sep _ (Finmap.mem_keys.mp mi) (Finmap.mem_keys.mp mf)
  rw [old.eq,Finmap.keys_union,dom]
  constructor <;> ext i <;> simp only [Finset.mem_union,Finset.mem_sdiff] <;>
    have off : i ∈ z.storage.keys → i ∉ f.keys := fun m => Finset.disjoint_left.mp sep m <;>
    tauto

theorem released {k : ℕ} (go : (program back).Runs s t k s.size)
    (old : Split s.heap z.storage f) (header : z.addr ∈ f) :
    let P := program back
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
      call.time ≤ k ∧ call.space ≤ s.size ∧
      ∀ i ∈ z.storage.keys \ y.storage.keys, ∃ u ∈ call.states, Hardware.Releases u i := by
  obtain ⟨last,halt,call,time,space,release⟩ := Hardware.audited go
  refine ⟨last,halt,call,time,space,?_⟩
  rw [←(out.domain old header).2]
  intro i mi
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp mi
  exact release i (.inl (Finmap.mem_keys.mp m)) (fun hit => n (Finmap.mem_keys.mpr hit))

theorem empty (done : kept back pre post = []) :
    y.inner = [] ∧ y.storage = ∅ ∧ y.handle = .nil ∧
      t.heap.lookup z.addr = some (siteRow y .nil .nil l r w) := by
  have vs : y.inner = [] := by rw [out.shape];exact done
  obtain ⟨p,q,n,tree,_,part⟩ := out.tree
  have eq : y.entries = [] := by simp [SiteData.entries,vs]
  rw [eq] at tree
  obtain ⟨items,model,seq,left,right⟩ := tree.unpack
  have nil : items = [] := by simpa [FingerTree24SplitJoin.entries] using seq
  subst items
  rcases model with ⟨root,_,_,heap⟩|⟨_,_,rep⟩
  · exact ⟨vs,heap,root,by
      have hd := (swapSplit part).read (Finmap.lookup_insert _)
      rw [left,right] at hd
      exact hd⟩
  exact (rep.nonempty rfl).elim

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Result
