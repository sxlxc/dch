module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Engine Fusion Dispatch

variable {s u v : State} {a : Phase.Queue} {f : Heap} {j : Fusion.Job}
    {xs ys : List SiteData} {w peak r p i : ℕ}

theorem phaseOne_to_fuse_nil (first : PhaseResult s u [] a r p i)
    (empty : saved s (cell 25) = .nil) : TapeAt u a s.heap [] := by
  obtain ⟨rfl,rfl⟩ := first.visited.from_nil
  exact ⟨⟨∅,by rw [empty];exact .nil,Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,
    by simp,le_rfl⟩

theorem fuse_to_phaseTwo_nil (built : Fused side v f [] xs ys) :
    Phase.Valid (candidates side v) ys.reverse v.size 0 0 := by
  obtain ⟨head,_,zero,_⟩ := built.rows (by simp)
  have empty := List.length_eq_zero_iff.mp built.cells.length.2
  rw [empty,List.reverse_nil] at head ⊢
  exact Phase.valid_nil head zero

def resolved (d : BoundRec) := d.kind = .established ∨ d.kind = .equality

private theorem dispatch_terminal {z : SiteData} (l : resolved z.lo) (h : resolved z.hi)
    (root : z.handle = .nil) : action z = .terminal := by
  rcases l with l | l <;> rcases h with h | h <;>
    norm_num [action,choose,l,h,Kind.code,root]

/-- When the reverse span is empty and both endpoints have been resolved,
the actual closed tree is empty. Its header can be suspended in one dispatch. -/
theorem fuse_to_phaseTwo_terminal (built : Fused side v f [j] xs ys) (bounds : j.endpoints f)
    (diff : j.revLo.addr ≠ j.revHi.addr) (empty : j.vs = [])
    (l : resolved j.revLo) (h : resolved j.revHi)
    (events : ∀ y ∈ ys, TerminalStream v y) :
    Phase.Valid (candidates side v) ys.reverse (v.size+1) 0 0 := by
  obtain ⟨head,_,zero,rows,trees,_⟩ := built.rows (by simpa using bounds)
  have one : ∃ y, ys = [y] ∧ y.lo = j.revLo ∧ y.hi = j.revHi ∧ y.inner = j.vs ∧ y.addr ∉ f := by
    cases built.cells with
    | cons result more =>
      rw [List.length_eq_zero_iff.mp more.length.2]
      exact ⟨_,rfl,result.candidate.1,result.candidate.2.1,result.candidate.2.2.1,
        fun m => result.fresh (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr m))))⟩
  obtain ⟨y,rfl,lo,hi,vs,fresh⟩ := one
  rw [List.reverse_singleton] at rows head trees ⊢
  have sep : SeparateBounds y := by
    rw [SeparateBounds,lo,hi]
    exact ⟨fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some bounds.2.2.1.1),
      fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some bounds.2.2.2.1),diff⟩
  have ytree := trees y List.mem_cons_self
  have items := vs.trans empty
  have root : y.handle = .nil := by
    have tree := ytree.tree
    rw [show y.entries = [] by simp [SiteData.entries,items]] at tree
    exact (SplitterFast.closed_empty tree).1
  have tag := dispatch_terminal (lo.symm ▸ l) (hi.symm ▸ h) root
  have flags : saved (candidates side v) (arg 1) = {y with closed := true}.flags := by
    rw [← ytree.closed,show {y with closed := y.closed} = y from rfl,ytree.flags.1]
    simp (disch := apply slots_ne; decide) only
      [reg_saved,candidates,Store.put,Function.update_of_ne,Function.update_self]
  have ev : TerminalStream (candidates side v) y := (events _ List.mem_cons_self).move rfl
    fun i => preserved_candidates side v _ (by simp [Protected,Emit.source,cell];omega)
  obtain ⟨_,_,_,_,data⟩ := terminal_rows rows head tag root items sep flags ev
  exact Phase.valid_terminal tag head zero data

end DCH.Unified.Merger.DisjointCoreTwoPhase
