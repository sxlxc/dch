module
public import DCH.Unified.Merger.Splitter.ClosedQuery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

/-! Address-independent entry points. The casts below only change the
length witness. No key, address, rank or color bit is computed by a cast. -/

abbrev Entries := List (ℝ × Word)

def reindex {n m : ℕ} (c : ProtectedColoring n) (e : m = n) : ProtectedColoring m :=
  ⟨⟨c.redEnd.val,by rw [e];exact c.redEnd.isLt⟩,⟨c.beforeBlue.val,by rw [e];exact c.beforeBlue.isLt⟩⟩

theorem size_eq {xs : List Item} {es : Entries} (e : values xs = es) : xs.length = es.length := by
  simpa [values] using congrArg List.length e

def EntriesRep (scale : ℕ) (handle : Word) (es : Entries) (old : ProtectedColoring es.length)
    (phi : ℕ) (owned : Rows) :=
  ∃ xs : List Item, ∃ e : values xs = es,
    ClosedTreeRep scale handle xs (reindex old (size_eq e)) phi owned

def EntryOracle (code : Program) (cost : ℕ) (f : Rows) (red blue : Word)
    (es : Entries) (c : ProtectedColoring es.length) :=
  ∀ (i : Fin es.length) (s : Color.State) (a : ℕ), Scan.Extends f s.heap →
    s.reg (Color.port 4) = red → s.reg (Color.port 5) = blue → s.reg (Color.port 1) = .ptr a →
    Points s.heap (.ptr a) es[i].2 →
    ∃ t, code.Runs s t cost s.size ∧ t.heap = s.heap ∧
      t.reg (Color.port 2) = bitWord (c.inspect (i.val+1)).1 ∧
      t.reg (Color.port 3) = bitWord (c.inspect (i.val+1)).2 ∧
      ∀ j : Fin 32, j ≠ 2 → j ≠ 3 → t.reg (Color.port j) = s.reg (Color.port j)

variable {scale phi cost : ℕ} {handle red blue : Word} {es : Entries} {h f : Rows}
  {old c : ProtectedColoring es.length} {oracle : Program} {xs : List Item}

theorem EntryOracle.items (o : EntryOracle oracle cost f red blue es c) (e : values xs = es) :
    Oracle oracle cost f red blue xs (reindex c (size_eq e)) := by
  intro i s a ext r b addr pt
  have hi : i.val < es.length := by rw [←size_eq e];exact i.isLt
  apply o ⟨i.val,hi⟩ s a ext r b addr
  have eq : es[i.val].2 = xs[i].payload := by
    subst es
    simp [values]
  change Points s.heap (.ptr a) es[i.val].2
  rw [eq];exact pt

theorem EntriesRep.space (a : EntriesRep scale handle es old phi h) :
    h.keys.card ≤ C scale*(1+es.length) := by
  obtain ⟨_,e,r⟩ := a
  rw [←size_eq e,C,Nat.add_mul];have := r.space;omega

theorem EntriesRep.sorted (a : EntriesRep scale handle es old phi h) :
    (es.map Prod.fst).Pairwise (· < ·) := by
  obtain ⟨xs,rfl,r⟩ := a
  simpa [values,Function.comp_def] using r.sorted

theorem close_entries {s : Mem} (scale : ℕ) (a : OpenTreeRep s xs phi h f) :
    ∃ t q g k, closeTreeRoutine.Runs s t k (f.keys.card+C scale*(1+xs.length)) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧
      EntriesRep scale (t.reg 0) (values xs) (allBoth (values xs).length) q g ∧
      k+q ≤ scale*phi+C scale*(1+xs.length) := by
  obtain ⟨t,q,g,k,go,heap,d,r,fee⟩ := closeTreeRoutine_runs scale a
  refine ⟨t,q,g,k,go,heap,d,⟨xs,rfl,?_⟩,fee⟩
  have cast (n m : ℕ) (e : m = n) : reindex (allBoth n) e = allBoth m := by subst n;rfl
  rw [cast];exact r

theorem reclaim_entries {s : Mem} (a : EntriesRep scale (s.reg 0) es old phi h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    ∃ t, reclaimClosedTreeRoutine.Runs s t (C scale*(1+h.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨_,_,r⟩ := a
  obtain ⟨t,go,out⟩ := reclaimClosedTreeRoutine_runs r heap d
  exact ⟨t,go.mono (Nat.mul_le_mul_right _ (by unfold C;omega)) le_rfl,out⟩

def EntryReply (scale : ℕ) (es : Entries) (c : ProtectedColoring es.length)
    (t : Color.State) (f : Rows) (q due : ℕ) :=
  (t.reg (Color.port 29) = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧ due = 0 ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ EntriesRep scale (t.reg (Color.port 0)) es c q h) ∨
  (t.reg (Color.port 29) = .scalar 1 ∧ ∃ i m p a xs, c.Uncolored i ∧ values xs = es ∧
    xs[i-1]? = some m ∧ t.reg (Color.port 1) = .ptr m.addr ∧
    t.reg (Color.port 15) = num i ∧ t.reg (Color.port 2) = .scalar m.key ∧
    t.reg (Color.port 3) = m.payload ∧ OpenTreeRep (base t) xs p a f ∧
    q = scale*p ∧ due = scale*splitAllowance es.length i)

theorem query_entries {s : Color.State}
    (r : EntriesRep scale (s.reg (Color.port 0)) es old phi h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) es c) :
    ∃ t q due w, (queryTreeRoutine oracle).Runs s t w (f.keys.card+C scale*(1+es.length)) ∧
      EntryReply scale es c t f q due ∧ w+(1+cost)*(q+due) ≤ (1+cost)*(phi+C scale) := by
  obtain ⟨xs,e,a⟩ := r
  obtain ⟨t,q,w,run,_,due,out,fee⟩ := queryTreeRoutine_runs (s:=s) a heap d
    (c:=reindex c (size_eq e)) ⟨hm.1,hm.2⟩ (o.items e)
  rw [size_eq e] at run
  refine ⟨t,q,due,w,run,?_,fee⟩
  rcases out with ⟨z,cov,zero,g,eq,dg,b⟩|⟨flag,i,m,p,g,hit,_,_,idx,pt,_,rk,key,pay,rep,val,credit,_⟩
  · exact .inl ⟨z,cov,zero,g,eq,dg,xs,e,b⟩
  · rw [size_eq e] at credit
    exact .inr ⟨flag,i,m,p,g,xs,hit,e,idx,pt,rk,key,pay,rep,val,credit⟩

end DCH.Unified.Merger.Splitter.ClosedTree
