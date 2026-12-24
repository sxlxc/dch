module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSeal
import Mathlib.Tactic

/-! A suspended join with an empty outer tree is paid back by moving its packet into the other tree. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Start.Trim.Joined (prepare prepare_runs Two Guards total fee)

def endFar := seq flipCode (liftCode fastSplitter.close)

theorem two_close (rep : Two s back (traversal back es) far credit f)
    (ne : es ≠ []) (bound : Guards back (pure es back) far) :
    ∃ t h phi, Run endFar s t 66 (s.size+1) ∧ Split t.heap h f ∧
      Fresh (t.reg 0) es phi h ∧ total es phi ≤ credit := by
  obtain ⟨l,r,k,j,a,b,eq,rfl,rfl,first,last,sp,dis,_⟩ := rep
  have len := congrArg List.length eq
  have full : es.length ≤ r.length := by
    cases back <;> simpa [pure,Guards] using bound
  have e : l = [] := by
    apply List.length_eq_zero_iff.mp
    cases back <;> simp only [traversal,List.length_append,List.length_reverse,
      Bool.false_eq_true,ite_false,ite_true] at len <;> omega
  subst l
  have empty := (root_nil first).2 (by cases back <;> rfl)
  have heap := sp.eq
  rw [empty,Finmap.empty_union] at heap
  have all : traversal back r = es := by
    rw [List.nil_append] at eq
    rw [←eq];cases back <;> simp [traversal]
  rw [all] at last ⊢
  obtain ⟨u,sw,k⟩ := flip_runs s
  have rep : Rep (u.reg 0) (u.reg 24) (u.reg 25) es j b := by
    rw [k.root,k.left,k.right];exact last
  obtain ⟨t,g,close,tree,fresh⟩ := fresh_runs rep (k.heap.trans heap) dis ne
  have sz := sw.output_size
  exact ⟨t,g,_,((lifted sw).seq (lifted close)).mono le_rfl (by omega),tree,fresh,
    Nat.le_add_left _ _⟩

def settle (back : Bool) := seq (prepare back) endFar

def settleFee := rate_sp * fee + 99

theorem settle_runs (rep : Wrapped true JoinedRep (s.reg 0) es (pure es back) p h)
    (sp : Split s.heap h f) (ne : es ≠ []) :
    ∃ t g k w, Run (settle back) s t w (s.size+2*es.length+2) ∧
      Split t.heap g f ∧ Fresh (t.reg 0) es k g ∧
      w + rate_sp*k ≤ rate_sp*p + settleFee := by
  obtain ⟨u,n,c,w,go,pair,guards,_,paid⟩ := prepare_runs rep sp back
  obtain ⟨t,g,k,run,part,one,amt⟩ := two_close pair ne guards
  have := Full.Run.output go
  simp only [total] at paid amt
  exact ⟨t,g,k,_,(go.seq run).mono le_rfl (by omega),part,one,by unfold settleFee;omega⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
