module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingIssue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open PerturbCmp
namespace Crossing

open FingerTree24SplitJoin (Rep)

def finish (back : Bool) : Machine :=
  .seq (port 27) ((patch back).toRoutine (port 27)) issue

structure Result (t : State) (z y : SiteData) (back : Bool) (c : Contact)
    (l r w : Word) : Prop where
  inv : (boundary z back).kind = .inverted
  changed : boundary y back = c.bound (boundary z back)
  other : boundary y (!back) = boundary z (!back)
  head : (low t).reg 0 = .ptr y.addr
  bound : t.heap.lookup (boundary y back).addr = some (boundRow (boundary y back))
  line : t.heap.lookup c.old.addr = some (lineRow c.line)
  tree : ∃ p q m, t.heap.lookup y.addr = some (siteRow y p q l r w) ∧
    Rep y.handle p q y.entries m y.storage ∧ y.splitterPhi = fastSplitter.openPhi y.entries m ∧
    Seed.Contains y.storage t.heap
  stream : ∃ phy pool es xs v, let ys := Emit.cons (Emit.ticket v c.query) xs
    DisjointCoreBack.LocalSearch.Stream t.heap phy pool es ys ∧ (ys.map Event.slot).Nodup ∧
    saved t (Emit.source 3) = headE ys ∧ t.size + xs.length = v.size + ys.length

variable {s u : State} {f phy : Heap} {z y : SiteData} {back : Bool} {c : Contact}
    {pool : Finset Point} {es : Entries} {xs : List Event} {p q l r w : Word} {m : ℕ}

theorem finish_runs (a : Issue s f z back c phy pool es xs)
    (bank : saved u = saved s) (cur : (low u).reg 0 = .ptr y.addr)
    (same : y.addr = z.addr ∧ y.lo = z.lo ∧ y.hi = z.hi)
    (sp : Split u.heap y.storage (f.insert y.addr (siteRow y p q l r w)))
    (rep : Rep y.handle p q y.entries m y.storage) (phi : y.splitterPhi = fastSplitter.openPhi y.entries m)
    (data : RowsAt (f.erase z.addr) (boundary z back) c back) :
    ∃ t, (finish back).Runs u t 88 (u.size+1) ∧ (∀ i, i ≠ Emit.source 3 → saved t i = saved s i) ∧
      Result t z (c.finish y back) back c l r w ∧
      (∀ i, Outside i z back c → ∀ row, f.lookup i = some row → t.heap.lookup i = some row) ∧
      ∃ v, let ys := Emit.cons (Emit.ticket v c.query) xs
        saved v = saved s ∧ DisjointCoreBack.LocalSearch.Stream t.heap phy pool es ys ∧
        (ys.map Event.slot).Nodup ∧ saved t (Emit.source 3) = headE ys ∧
        t.size + xs.length = v.size + ys.length := by
  let g := f.insert y.addr (siteRow y p q l r w)
  have eq : boundary y back = boundary z back := by
    simp [DisjointCoreFront.boundary,same.2.1,same.2.2]
  have inc : Seed.Contains (f.erase z.addr) g := by
    intro i r lk
    have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1
    rw [Finmap.lookup_erase_ne ne] at lk
    exact (Finmap.lookup_insert_of_ne _ (same.1.symm ▸ ne)).trans lk
  have rows := data.mono inc
  have embed' : Seed.Contains g u.heap := fun _ _ lk => (swapSplit sp).read lk
  have lk : u.heap.lookup y.addr = some (siteRow y p q l r w) :=
    embed' _ _ (Finmap.lookup_insert _)
  obtain ⟨v,one,k,hp⟩ := patch_runs cur lk (by rw [bank];exact a.divider)
    (eq.symm ▸ rows.mono embed')
  rw [eq] at hp
  have frame (i) (d : Outside i z back c) (row) (h : f.lookup i = some row) :
      v.heap.lookup i = some row := by
    rw [hp,replace,Finmap.lookup_insert_of_ne _ d.2.1,Finmap.lookup_insert_of_ne _ d.2.2]
    exact embed' _ _ ((Finmap.lookup_insert_of_ne _ (same.1.symm ▸ d.1)).trans h)
  obtain ⟨t,two,ext,ptr,head,seq,nd,sz,keep⟩ := issue_runs a (k.trans bank) frame
  obtain ⟨part,bound,line⟩ := apply_rows sp rows
  have changed : boundary (c.finish y back) back = c.bound (boundary z back) := by
    rw [← eq];cases back <;> rfl
  have addr : (c.finish y back).addr = y.addr := by cases back <;> rfl
  have d₁ := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some data.bound.choose_spec)).1.symm
  have d₂ := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some data.edge)).1.symm
  refine ⟨t,(Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega),
    keep,⟨data.inv,changed,?_,by rw [addr,same.1];exact ptr,?_,ext _ _ (hp.symm ▸ line),
    ⟨p,q,m,?_,?_,?_,?_⟩,phy,pool,es,xs,v,seq,nd,head,sz⟩,
    fun i d row lk => ext _ _ (frame i d row lk),v,k.trans bank,seq,nd,head,sz⟩
  · cases back
    · exact same.2.2
    exact same.2.1
  · rw [changed];exact ext _ _ (hp.symm ▸ bound)
  · apply ext
    rw [addr,hp,replace,Finmap.lookup_insert_of_ne _ (same.1.symm ▸ d₁),
      Finmap.lookup_insert_of_ne _ (same.1.symm ▸ d₂)]
    cases back <;> exact lk
  · cases back <;> exact rep
  · cases back <;> exact phi
  intro i row h
  apply ext
  rw [hp]
  apply part.read
  cases back <;> exact h

end Crossing

end DCH.Unified.Merger.DisjointCoreTwoPhase
