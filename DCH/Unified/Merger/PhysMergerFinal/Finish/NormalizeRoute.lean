module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeJoined
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeMode
import Mathlib.Tactic

/-! Dispatch on the two root pointers of a suspended joined splitter. -/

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

variable {o : ClosedTree.Program} {allow : ℕ}

def Effort (o : ClosedTree.Program) (s : Mem) (es : Entries) (c : ProtectedColoring es.length)
    (p : ℕ) (f : Heap) (allow : ℕ) :=
  ∃ t g k w, Run o s t w (s.size+2*es.length+2) ∧ Split t.heap g f ∧
    (Fresh (t.reg 0) es k g ∨
      k = p ∧ Safe (t.reg 0) es p g ∧ Firm (t.reg 0) g ∧ Normal.Result (t.reg 0) es c p g) ∧
    w + rate_sp*k ≤ rate_sp*p + allow

theorem Effort.before {o' : ClosedTree.Program} {k l : ℕ}
    (body : Effort o t es c p f allow)
    (extra : allow + k ≤ l)
    (chain : ∀ {u w}, Run o t u w (t.size+2*es.length+2) →
      Run o' s u (w+k) (s.size+2*es.length+2)) :
    Effort o' s es c p f l := by
  obtain ⟨u,g,m,w,go,sp,after_,paid⟩ := body
  exact ⟨u,g,m,_,chain go,sp,after_,by omega⟩

theorem Effort.one {a b : Fin 32} {o' : ClosedTree.Program} {l : ℕ}
    (body : Effort o s es c p f allow) (yes : s.reg a = s.reg b)
    (extra : allow + 1 ≤ l) : Effort (branch a b o o') s es c p f l := by
  apply body.before extra
  intro u w r
  exact (Run.yes yes r).mono le_rfl (by omega)

theorem Effort.two {a b : Fin 32} {o' : ClosedTree.Program} {l : ℕ}
    (body : Effort o s es c p f allow) (no : s.reg a ≠ s.reg b)
    (extra : allow + 1 ≤ l) : Effort (branch a b o' o) s es c p f l := by
  apply body.before extra
  intro u w r
  exact (Run.no no r).mono le_rfl (by omega)

theorem Effort.step {a : Code} {k l : ℕ}
    (body : Effort o t es c p f allow) (op : a.Runs s t k s.size)
    (sz : t.size = s.size) (extra : allow + (k+1) ≤ l) :
    Effort (seq (liftCode a) o) s es c p f l := by
  apply body.before extra
  intro u w r
  exact ((lifted op).seq r).mono (by omega) (by omega)

def splitRoute := branch 30 27 (settle false)
  (branch 31 27 (settle true) (liftCode (eraseJoined.toRoutine 27)))

theorem split_runs (rep : Wrapped true JoinedRep (s.reg 0) es c p h)
    (ne : es ≠ []) (sp : Split s.heap h f) (nil : s.reg 27 = .nil)
    (hd : ∃ i r, s.reg 0 = .ptr i ∧ h.lookup i = some r ∧ s.reg 30 = r 0 ∧ s.reg 31 = r 4) :
    Effort splitRoute s es c p f (settleFee+5) := by
  obtain ⟨i,r,ptr,lk,lo,hi⟩ := hd
  have vac (back : Bool) (eq : r (vacant back) = .nil) :
      Effort (settle back) s es c p f settleFee := by
    have pure_ : Wrapped true JoinedRep (s.reg 0) es (pure es back) p h := by
      rw [ptr] at rep ⊢
      exact empty_open rep lk eq
    obtain ⟨t,g,k,w,go,sp,after_,paid⟩ := settle_runs pure_ sp ne
    exact ⟨_,_,_,_,go,sp,.inl after_,paid⟩
  by_cases e : s.reg 30 = s.reg 27
  · exact (vac false (lo.symm.trans (e.trans nil))).one e (by omega)
  apply Effort.two (allow:=settleFee+4) _ e le_rfl
  by_cases e' : s.reg 31 = s.reg 27
  · exact (vac true (hi.symm.trans (e'.trans nil))).one e' (by omega)
  apply Effort.two (allow:=3) _ e' (by omega)
  have middle : ¬ Endpoint c := by
    rw [ptr] at rep
    obtain ⟨v,a,⟨j,same,_,rfl⟩,rep⟩ := rep
    cases same
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact middle_end rep (fun h => e (lo.trans (h.trans nil.symm)))
      (fun h => e' (hi.trans (h.trans nil.symm)))
  have occ : ∀ j row, s.reg 0 = .ptr j → h.lookup j = some row → row 0 ≠ .nil ∧ row 4 ≠ .nil := by
    intro j row eq read
    cases ptr.symm.trans eq
    obtain rfl := Option.some.inj (lk.symm.trans read)
    exact ⟨fun h => e (lo.trans (h.trans nil.symm)),fun h => e' (hi.trans (h.trans nil.symm))⟩
  obtain ⟨t,g,go,sp,tree,ok,nonempty⟩ := joined_runs rep sp nil occ
  exact ⟨_,_,p,_,(lifted go).mono le_rfl (by omega),sp,
    .inr ⟨rfl,ok,fun j r e lk _ => nonempty j r e lk,.inr ⟨ne,true,tree⟩,fun end_ => (middle end_).elim⟩,by omega⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
