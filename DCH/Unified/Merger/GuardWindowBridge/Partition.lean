module

public import DCH.Unified.Merger.GuardWindowBridge.Mark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Crossing
open SymbolicApply Cut
variable {s : Mem} {xs past : Entries} {bs : List Cut.Boundary} {z : Word}

def loop : CertRefine.Program := repeatWhileNeq 1 3 8 body

theorem loop_runs (rows : PatchListRows s.heap (patchNextWord xs) xs)
    (path : Path s.heap z bs) (nd : (bs.map Cut.Boundary.addr).Nodup)
    (dis : List.Disjoint (bs.map Cut.Boundary.addr) (xs.map Prod.fst))
    (cur : s.reg 0 = patchNextWord xs) (prev : s.reg 2 = previous past)
    (site : s.reg 1 = first z bs) (endp : s.reg 3 = z) (nil : s.reg 8 = .nil)
    (low : ∀ b ∈ bs, ∀ a ∈ past, a.2.pt.1 < b.x)
    (ord : bs.Pairwise (fun a b => a.x ≤ b.x)) :
    ∃ t, loop.Runs s t (12*xs.length+25*bs.length+1) s.size ∧
      t.heap.keys = s.heap.keys ∧ t.reg 0 = patchNextWord (remaining xs bs) ∧
      (∀ i ∉ bs.map Cut.Boundary.addr, t.heap.lookup i = s.heap.lookup i) ∧
      ∀ b ∈ bs, t.heap.lookup b.addr = some (stamp (past++xs) b) := by
  induction bs generalizing s xs past with
  | nil =>
    exact ⟨s,(whileNeq_done (site.trans endp.symm)).mono (by omega) le_rfl,rfl,cur,
      fun _ _ => rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨lk,bound,next,ne,tail⟩ := path
    obtain ⟨away,unique⟩ := List.nodup_cons.mp nd
    have neq : s.reg 1 ≠ s.reg 3 := by rw [site,endp];exact ne
    obtain ⟨u,run,heap,out,addr,p,stop,empty,roof⟩ :=
      mark rows cur prev site nil lk bound (low b List.mem_cons_self)
    have dec : width b.x xs + (rest b.x xs).length = xs.length := by
      unfold width rest;rw [← List.length_append,List.takeWhile_append_dropWhile]
    have sub : (rest b.x xs).map Prod.fst ⊆ xs.map Prod.fst :=
      List.map_subset _ (List.dropWhile_subset ..)
    have kept : PatchListRows u.heap (patchNextWord (rest b.x xs)) (rest b.x xs) := by
      rw [heap]; exact preserveRows roof (fun m => dis List.mem_cons_self (sub m)) _
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨t,go,keys,result,same,hit⟩ := ih kept (by rw [heap];exact tail.change away _) unique
      (fun _ m n => dis (.tail _ m) (sub n)) out p (addr.trans next) (stop.trans endp) empty
      (by
        intro c m a n
        rcases List.mem_append.mp n with l|r
        · exact low c (.tail _ m) a l
        exact lt_of_lt_of_le (of_decide_eq_true ((List.all_eq_true.mp (List.all_takeWhile (p:=before b.x) (l:=xs))) _ r)) (lt c m)) sorted
    have le := run.output_size
    refine ⟨t,(whileNeq_step neq run go).mono (by rw [List.length_cons];omega) (by omega),
      ?_,result,?_,?_⟩
    · rw [keys,heap,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)]
    · intro i n
      simp only [List.map_cons,List.mem_cons,not_or] at n
      rw [same i n.2,heap,Finmap.lookup_insert_of_ne _ n.1]
    intro c m
    rcases List.mem_cons.mp m with rfl|k
    · rw [same _ away,heap,Finmap.lookup_insert]
    simpa only [List.append_assoc,rest,List.takeWhile_append_dropWhile] using hit c k

def SpansEdge (xs : Entries) (x : ℝ) (i j : ℕ) :=
  ∃ (ys zs : Entries) (u v : TaggedPoint), xs = ys ++ (i,u)::(j,v)::zs ∧ u.pt.1 < x ∧ x < v.pt.1

theorem exact_pair {b : Cut.Boundary} (order : xs.Pairwise (fun a b => a.2.pt.1 < b.2.pt.1))
    (i j : ℕ) :
    (stamp xs b 6 = .ptr i ∧ stamp xs b 7 = .ptr j) ↔ SpansEdge xs b.x i j := by
  simp +decide only [stamp,Function.update_self,Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7)]
  constructor
  · intro h
    have eq : xs.takeWhile (before b.x) ++ rest b.x xs = xs := List.takeWhile_append_dropWhile ..
    cases e : rest b.x xs with
    | nil => simp [e,left] at h
    | cons a zs =>
      rw [e] at h eq
      rw [left] at h
      split at h
      · rename_i gt
        cases t : xs.takeWhile (before b.x) using List.reverseRecOn with
        | nil => simp [t,previous,patchNextWord] at h
        | append_singleton ys y =>
          have m : y ∈ xs.takeWhile (before b.x) := by simp [t]
          have lt : y.2.pt.1 < b.x := of_decide_eq_true ((List.all_eq_true.mp (List.all_takeWhile (p:=before b.x) (l:=xs))) _ m)
          rw [t,List.append_assoc] at eq
          rcases a with ⟨j',v⟩
          rcases y with ⟨i',u⟩
          simp [t,previous,patchNextWord] at h
          exact ⟨ys,zs,u,v,by rw [← h.1,← h.2];exact eq.symm,lt,gt⟩
      simp at h
  rintro ⟨ys,zs,u,v,rfl,l,r⟩
  have low (a) (m : a ∈ ys) : a.2.pt.1 < b.x :=
    ((List.pairwise_append.mp order).2.2 a m _ List.mem_cons_self).trans l
  obtain ⟨a,c⟩ := splitPast low ((i,u)::(j,v)::zs)
  rw [a,c]
  simp [rest,before,l,not_lt.mpr r.le,left,r,previous,patchNextWord]

end Crossing

end DCH.Unified.Merger.GuardWindowBridge
