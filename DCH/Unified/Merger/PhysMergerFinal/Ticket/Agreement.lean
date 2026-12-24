module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventHeap
import Mathlib.Tactic

/-! An event head fixes the complete physical list of slots, rows, and divider addresses. Search parameters and point labels may vary. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open GuardWindowBridge Schedule DisjointCoreBack PerturbCmp
open TieBookWrapper (Heap)

variable {h f g : Heap} {xs ys : List Event}

def Readable (h : Heap) (xs : List Event) :=
  ∀ pre e post, xs = pre ++ e::post →
    h.lookup e.slot = some e.row ∧ e.row 2 = .ptr e.query.sep ∧ e.row 3 = headE post

def SameRow (x y : Event) := x.row = y.row ∧ x.query.sep = y.query.sep

theorem agreement (a : Readable h xs) (b : Readable h ys) (top : headE xs = headE ys) :
    Emit.eventHeap xs = Emit.eventHeap ys ∧ dividers xs = dividers ys ∧
    xs.Forall₂ SameRow ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨rfl,rfl,.nil⟩
    contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨lx,sx,nx⟩ := a [] _ _ rfl
      obtain ⟨ly,sy,ny⟩ := b [] _ _ rfl
      have addr : x.slot = y.slot := Word.ptr.inj top
      rw [addr] at lx
      have eq := Option.some.inj (lx.symm.trans ly)
      rw [eq] at nx sx
      have sep := Word.ptr.inj (sx.symm.trans sy)
      obtain ⟨slots,keys,rows⟩ := ih
        (fun pre _ _ h => a (x::pre) _ _ (congrArg (List.cons x) h))
        (fun pre _ _ h => b (y::pre) _ _ (congrArg (List.cons y) h)) (nx.symm.trans ny)
      refine ⟨?_,congrArg₂ List.cons sep keys,.cons ⟨eq,sep⟩ rows⟩
      rw [Emit.eventHeap,Emit.eventHeap,slots,addr,eq]

theorem same_subheap (left : CertRefine.Seed.Contains f h)
    (right : CertRefine.Seed.Contains g h) (same : f.keys = g.keys) : f = g := by
  apply Finmap.ext_lookup
  intro i
  have eq : i ∈ f ↔ i ∈ g := by rw [←Finmap.mem_keys,same,Finmap.mem_keys]
  by_cases mem : i ∈ f
  · obtain ⟨_,a⟩ := Finmap.mem_iff.mp mem
    obtain ⟨_,b⟩ := Finmap.mem_iff.mp (eq.mp mem)
    exact a.trans ((left _ _ a).symm.trans ((right _ _ b).trans b.symm))
  rw [Finmap.lookup_eq_none.mpr mem,Finmap.lookup_eq_none.mpr (mt eq.mpr mem)]

theorem unique_run {R F : ℕ} {p : Routine R F} {s t u : Store R F} {k n cap bound : ℕ}
    (run : p.Runs s t k cap) (other : p.Runs s u n bound) : t = u := by
  obtain ⟨_,eq,one,_⟩ := run.call
  obtain ⟨_,out,two,_⟩ := other.call
  exact eq.symm.trans ((congrArg p.memory (one.unique two).1).trans out)

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
