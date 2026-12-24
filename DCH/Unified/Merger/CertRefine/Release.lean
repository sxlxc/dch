module

public import DCH.Unified.Merger.CertRefine.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Release
open PointerMachine HeapFrame DCH.Merger.Physical DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
open scoped Classical

def ids (k : Cell → ℕ) (xs : List Cell) := xs.flatMap fun c => [c.addr,k c]

def Thread (h : Rows 10) (k : Cell → ℕ) : List Cell → Prop
  | [] => True
  | c :: cs => (∃ r, h.lookup c.addr = some r ∧ r 1 = head cs ∧ r 2 = .ptr (k c)) ∧
    k c ∈ h ∧ Thread h k cs

variable {k : Cell → ℕ} {xs : List Cell} {h g : Rows 10}

theorem Thread.lift (a : Thread h k xs)
    (eq : ∀ j ∈ ids k xs, g.lookup j = h.lookup j) : Thread g k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,n,b⟩,m,tail⟩ := a
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp m
    simp only [ids,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at eq
    exact ⟨⟨r,(eq _ (.inl rfl)).trans l,n,b⟩,
      Finmap.mem_iff.mpr ⟨v,(eq _ (.inr (.inl rfl))).trans rd⟩,
      ih tail (fun i mi => eq i (.inr (.inr mi)))⟩

def pop : Step 16 10 :=
  .seqList [.read 0 2 1,.read 0 1 2,.free 1,.free 0,.copy 2 0]

def loop : Program := repeatWhileNeq 0 8 8 (pop.toRoutine 8)

theorem loop_runs (s : Mem) (cur : s.reg 0 = head xs) (nil : s.reg 8 = .nil)
    (a : Thread s.heap k xs) (nd : (ids k xs).Nodup) :
    ∃ t, loop.Runs s t (11*xs.length+1) s.size ∧ t.size ≤ s.size ∧
      (∀ i, t.heap.lookup i = if i ∈ ids k xs then none else s.heap.lookup i) ∧
      t.reg 7 = s.reg 7 ∧ t.reg 8 = .nil := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,whileNeq_done (cur.trans nil.symm),le_rfl,by simp [ids],rfl,nil⟩
  | cons c cs ih =>
    obtain ⟨⟨r,l,n,b⟩,m,tail⟩ := a
    change (c.addr :: k c :: ids k cs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨ne,sa⟩,ca,nd⟩ := nd
    change s.reg 0 = .ptr c.addr at cur
    have mem : c.addr ∈ s.heap := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some l)
    have rem : c.addr ∈ s.heap.erase (k c) := Finmap.mem_erase.mpr ⟨ne,mem⟩
    let u : Mem := ⟨(((s.put 1 (.ptr (k c))).put 2 (head cs)).put 0 (head cs)).reg,
      (s.heap.erase (k c)).erase c.addr⟩
    have ev : pop.exec s = some u := by
      simp +decide [pop,Step.seqList,Step.exec,cur,l,b,n,Store.put,m,rem,u]
    have go : (pop.toRoutine 8).Runs s u 9 s.size := (Step.sound _ _ ev).1
    have size : u.size ≤ s.size :=
      (keys_erase_card_le _ _).trans (keys_erase_card_le _ _)
    have still (i : ℕ) (hi : i ∈ ids k cs) : u.heap.lookup i = s.heap.lookup i := by
      have x : i ≠ c.addr := fun e => sa (e ▸ hi)
      have y : i ≠ k c := fun e => ca (e ▸ hi)
      exact (Finmap.lookup_erase_ne x).trans (Finmap.lookup_erase_ne y)
    obtain ⟨t,run,sz,lookup,keep,zero⟩ := ih u (by simp [u,Store.put])
      (by simp +decide [u,Store.put,nil]) (tail.lift still) nd
    have dif : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
    refine ⟨t,(whileNeq_step (g:=8) dif go run).mono (by rw [List.length_cons];omega)
      (by omega),sz.trans size,?_,keep.trans (by simp +decide [u,Store.put]),zero⟩
    intro i
    rw [lookup]
    change _ = if i ∈ c.addr :: k c :: ids k cs then _ else _
    by_cases x : i = c.addr
    · subst i; simp [u]
    by_cases y : i = k c
    · subst i; simp [u,Finmap.lookup_erase_ne x]
    simp [x,y,u,Finmap.lookup_erase_ne x,Finmap.lookup_erase_ne y]

end DCH.Unified.Merger.CertRefine.Release
