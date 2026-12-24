module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.QueueReturn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack
namespace Emit

def eventHeap : List Event → Heap
  | [] => ∅
  | e::es => (eventHeap es).insert e.slot e.row

variable {xs : List Event} {h f phy : Heap} {pool : Finset Point} {es : Entries}

theorem event_keys (xs : List Event) :
    (eventHeap xs).keys = (xs.map Event.slot).toFinset := by
  induction xs <;> simp_all [eventHeap,DCH.Unified.JoinDelete.keys_insert_eq]

theorem event_size (nd : (xs.map Event.slot).Nodup) :
    (eventHeap xs).keys.card = xs.length := by
  rw [event_keys,List.toFinset_card_of_nodup nd,List.length_map]

theorem event_read (i : ℕ) (m : i ∈ eventHeap xs) :
    ∃ e ∈ xs, e.slot = i ∧ (eventHeap xs).lookup i = some e.row := by
  induction xs with
  | nil => exact (Finmap.notMem_empty m).elim
  | cons e xs ih =>
    rw [eventHeap] at m ⊢
    by_cases eq : i = e.slot
    · subst i
      exact ⟨e,List.mem_cons_self,rfl,Finmap.lookup_insert _⟩
    obtain ⟨a,mem,key,lk⟩ := ih ((Finmap.mem_insert.mp m).resolve_left eq)
    exact ⟨a,.tail _ mem,key,(Finmap.lookup_insert_of_ne _ eq).trans lk⟩

theorem stream_split (src : LocalSearch.Stream h phy pool es xs) :
    ∃ f, Split h (eventHeap xs) f := by
  have sub : Seed.Contains (eventHeap xs) h := by
    intro i r lk
    obtain ⟨e,m,rfl,rd⟩ := event_read i (Finmap.mem_of_lookup_eq_some lk)
    rw [Option.some.inj (lk.symm.trans rd)]
    exact live src e m
  obtain ⟨f,sp,_⟩ := separate sub
  exact ⟨f,sp⟩

theorem split_unique {g : Heap} (left : Split h (eventHeap xs) f)
    (right : Split h (eventHeap xs) g) : f = g := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ eventHeap xs
  · rw [Finmap.lookup_eq_none.mpr (left.sep i m),Finmap.lookup_eq_none.mpr (right.sep i m)]
  exact (show h.lookup i = f.lookup i by rw [left.eq,Finmap.lookup_union_right m]).symm.trans
    (by rw [right.eq,Finmap.lookup_union_right m])

theorem collect_subset (xs : List Event) (i : ℕ) (m : i ∈ eventHeap (collect xs [])) :
    i ∈ eventHeap xs := by
  obtain ⟨e,mem,rfl,_⟩ := event_read i m
  obtain ⟨a,h,_,_,eq⟩ := origin mem
  rw [List.append_nil] at h
  rw [← Finmap.mem_keys,event_keys,List.mem_toFinset]
  exact List.mem_map.mpr ⟨a,h,eq⟩

theorem same_frame {g k : Heap} (left : Split h (eventHeap xs) f)
    (right : Split g (eventHeap (collect xs [])) k)
    (fr : ∀ i ∉ xs.map Event.slot, g.lookup i = h.lookup i)
    (size : k.keys.card = f.keys.card) : k = f := by
  have inc : Seed.Contains f k := by
    intro i r lk
    have off : i ∉ eventHeap xs := fun m => left.sep _ m (Finmap.mem_of_lookup_eq_some lk)
    have no : i ∉ xs.map Event.slot := by
      rwa [← List.mem_toFinset,← event_keys,Finmap.mem_keys]
    have a := fr i no
    rw [left.eq,right.eq,Finmap.lookup_union_right off,
      Finmap.lookup_union_right (mt (collect_subset xs i) off)] at a
    exact a.trans lk
  have sub : f.keys ⊆ k.keys := by
    intro i m
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (inc _ _ lk))
  have keys := Finset.eq_of_subset_of_card_le sub size.le
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
    exact (inc _ _ lk).trans lk.symm
  rw [Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none,← Finmap.mem_keys,← keys,Finmap.mem_keys]
  exact m

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
