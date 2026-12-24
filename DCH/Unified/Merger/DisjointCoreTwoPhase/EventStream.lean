module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Emit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Divide
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open DCH.Unified.JoinDelete (keys_insert_card_of_notMem)
namespace Emit

variable {s : State} {phy h : Heap} {pool : Finset Point} {es : Entries} {xs : List Event}

theorem live (seq : DisjointCoreBack.LocalSearch.Stream h phy pool es xs) :
    ∀ e ∈ xs, h.lookup e.slot = some e.row := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    rw [DisjointCoreBack.LocalSearch.Stream] at seq
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact seq.1
    exact ih seq.2.2.2.2.2 _ m

def routine := embed (code.toRoutine 27)

/-- Each new back-search event costs one row. Consecutive references
to the same divider allocate nothing. -/
theorem routine_runs (q : MergerBands.Update.Query)
    (head : (low s).reg 3 = headE xs) (seq : DisjointCoreBack.LocalSearch.Stream s.heap phy pool es xs)
    (nd : (xs.map Event.slot).Nodup) (sub : Seed.Contains phy s.heap)
    (valid : ∃ base, Valid base pool es (fresh (low s) q))
    (clip : Nonempty (Clipped phy (fresh (low s) q))) :
    let e := fresh (low s) q
    let ys := cons e xs
    ∃ t, routine.Runs s t 29 (s.size+1) ∧ saved t = saved s ∧
      (low t).reg 3 = headE ys ∧ t.heap = extend s.heap e xs ∧
      DisjointCoreBack.LocalSearch.Stream t.heap phy pool es ys ∧ (ys.map Event.slot).Nodup ∧
      Seed.Contains s.heap t.heap ∧ t.size + xs.length = s.size + ys.length := by
  intro e ys
  obtain ⟨u,go,ptr,heap⟩ := code_runs q head (live seq)
  obtain ⟨t,call,out,k⟩ := embed_runs go
  have eq : t.heap = extend s.heap e xs := (congrArg Store.heap out).trans heap
  refine ⟨t,call,k,by rw [out];exact ptr,eq,?_⟩
  have fr : e.slot ∉ s.heap := FingerTree24Mut.fresh_notMem_heap _
  have off : e.slot ∉ phy := by
    intro m
    obtain ⟨r,h⟩ := Finmap.mem_iff.mp m
    exact fr (Finmap.mem_of_lookup_eq_some (sub _ _ h))
  have ne : e.slot ∉ xs.map Event.slot := by
    intro m
    obtain ⟨x,n,p⟩ := List.mem_map.mp m
    exact fr (p ▸ Finmap.mem_of_lookup_eq_some (live seq x n))
  have ext : Seed.Contains s.heap (s.heap.insert e.slot e.row) := Divide.include_insert fr _
  have rest := seq.move (g:=s.heap.insert e.slot e.row) fun i m =>
    Finmap.lookup_insert_of_ne _ (fun eq => ne (eq ▸ m))
  have more : DisjointCoreBack.LocalSearch.Stream (s.heap.insert e.slot e.row) phy pool es (e::xs) :=
    ⟨Finmap.lookup_insert _,head,valid,clip,off,rest⟩
  have unique := List.nodup_cons.mpr (And.intro ne nd)
  have sz : (s.heap.insert e.slot e.row).keys.card = s.heap.keys.card + 1 :=
    keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys])
  rw [Store.size,Store.size,eq]
  have cases_ : (ys = xs ∧ extend s.heap e xs = s.heap) ∨
      (ys = e::xs ∧ extend s.heap e xs = s.heap.insert e.slot e.row) := by
    unfold ys
    cases xs with
    | nil => exact .inr ⟨rfl,rfl⟩
    | cons x xs => rw [cons,extend];split <;> simp
  rcases cases_ with ⟨same,h⟩|⟨same,h⟩ <;> rw [same,h]
  · exact ⟨seq,nd,fun _ _ a => a,rfl⟩
  exact ⟨more,unique,ext,by rw [sz,List.length_cons];omega⟩

theorem ordered {e : Event} (label : Event → Point)
    (ord : (xs.map label).Pairwise (fun a b => a.1 < b.1))
    (front : ∀ x ∈ xs, (label e).1 ≤ (label x).1)
    (key : ∀ x ∈ xs, e.row 2 = x.row 2 ↔ (label e).1 = (label x).1)
    (same : ∀ x ∈ xs, (label e).1 = (label x).1 → label e = label x) :
    let ys := (cons e xs).map label
    ys.Pairwise (fun a b => a.1 < b.1) ∧ ys.Nodup ∧
    ys.toFinset = insert (label e) (xs.map label).toFinset := by
  have nd {l : List Point} (a : l.Pairwise (fun p q => p.1 < q.1)) : l.Nodup :=
    a.imp fun h eq => h.ne (congrArg Prod.fst eq)
  cases xs with
  | nil => simp [cons]
  | cons x xs =>
    rw [cons]
    split
    · rename_i h
      have eq := same x List.mem_cons_self ((key _ List.mem_cons_self).mp h)
      exact ⟨ord,nd ord,by simp [eq]⟩
    rename_i h
    have lt := (front x List.mem_cons_self).lt_of_ne (mt (key x List.mem_cons_self).mpr h)
    have pw : (label e :: (x::xs).map label).Pairwise (fun a b => a.1 < b.1) := by
      refine List.pairwise_cons.mpr ⟨fun y m => ?_,ord⟩
      rw [List.map_cons] at m ord
      rcases List.mem_cons.mp m with rfl|m
      · exact lt
      exact lt.trans ((List.pairwise_cons.mp ord).1 _ m)
    exact ⟨pw,nd pw,by simp⟩

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
