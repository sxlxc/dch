module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Spawn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Divide
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open scoped Classical

variable {s t : State} {z a b x y : SiteData} {l r : Word}

/-- The two headers and the two exclusive stops are observable together
in the output heap, after both allocations and the release of the parent. -/
theorem Children.inherited (h : Children s t z a b x y l r) :
    t.heap.lookup x.addr = some (siteRow x ((low s).reg 24) ((low s).reg 25) l r (.ptr y.addr)) ∧
    t.heap.lookup y.addr = some (siteRow y ((low s).reg 8) ((low s).reg 9) l r (saved s (arg 8))) ∧
    t.heap.lookup x.hi.addr = some (boundRow x.hi l) ∧
    t.heap.lookup y.lo.addr = some (boundRow y.lo r) ∧
    x.hi.kind = .awaiting ∧ y.lo.kind = .awaiting := by
  obtain ⟨u,v,i,j,k,m,n,o,prev,next,w,st,_,right,left,rfl,rfl⟩ := h.created
  obtain ⟨_,xl,xh⟩ := left.rows
  obtain ⟨_,yl,yh⟩ := right.rows
  have yh := left.frame _ _ yh
  have yl := left.frame _ _ yl
  simp only [row,ite_true,Bool.false_eq_true,ite_false] at xl xh yl yh
  rw [right.kept 12 (by decide) (by decide),st.first] at xl
  rw [st.last] at yl
  rw [right.kept 24 (by decide) (by decide),right.kept 25 (by decide) (by decide),
    right.kept 12 (by decide) (by decide),right.kept 13 (by decide) (by decide),
    st.keep 24 (by decide),st.keep 25 (by decide),st.first,st.last,right.head] at xh
  rw [st.keep 8 (by decide),st.keep 9 (by decide),st.first,st.last,st.work] at yh
  exact ⟨xh,yh,xl,yl,rfl,rfl⟩

/-- The split retains the detached frame and adds exactly two triples.
A freed address may be reused by the allocator. -/
theorem Children.domain (h : Children s t z a b x y l r) (i : ℕ) :
    i ∈ t.heap ↔ i ∈ s.heap.erase z.addr ∨ i = x.addr ∨ i = y.addr ∨
      i = x.hi.addr ∨ i = y.lo.addr ∨ i ∈ (x.hi.line.map Line.addr).toList ∨
      i ∈ (y.lo.line.map Line.addr).toList := by
  obtain ⟨u,v,j,k,m,n,o,p,prev,next,w,st,_,right,left,rfl,rfl⟩ := h.created
  change i ∈ (low t).heap ↔ _
  rw [left.heap,right.heap,show (low u).heap = s.heap.erase z.addr from st.heap]
  simp only [BoundHeap,Finmap.mem_insert,child,pending,edge,ite_true,Bool.false_eq_true,
    ite_false,Option.map_some,Option.toList_some,List.mem_singleton]
  tauto

end DCH.Unified.Merger.DisjointCoreTwoPhase.Divide
