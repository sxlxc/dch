module
public import DCH.Unified.Merger.DisjointCoreBack.HullRun
public import DCH.Unified.Merger.DisjointCoreCreate.SiteAssemble
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

namespace Hull
variable {h : Heap} {z : Window} {v : TieBookWrapper.Data} {ps : List Point}
  {i : ℕ} {r : Row}

def Window.body (z : Window) (v : TieBookWrapper.Data) (ps : List Point) (h : Heap) :=
  (z.heap v ps h).erase z.root

/-- Expected values of fields outside the splice and the positions of the missing links. -/
structure Draft (z : Window) (v : TieBookWrapper.Data) (ps : List Point)
    (h : Heap) (i : ℕ) (r : Row) : Prop where
  other : i ≠ z.root
  prev : ∀ e ∈ z.edges v ps, i = e.2 → r 8 = .ptr e.1
  next : ∀ e ∈ z.edges v ps, i = e.1 → r 9 = .ptr e.2
  saved : ∀ j, (j = 8 → i ∉ (z.edges v ps).map Prod.snd) →
    (j = 9 → i ∉ (z.edges v ps).map Prod.fst) → Field h i j (r j)

theorem ext {g : Heap} (a : ∀ j, Field g i j (r j)) : g.lookup i = some r := by
  obtain ⟨q,lk,_⟩ := a 0
  suffices q = r by rwa [← this]
  funext j
  obtain ⟨u,rd,e⟩ := a j
  exact (congrFun (Option.some.inj (lk.symm.trans rd)) j).trans e

theorem Draft.get (a : Ready z v ps h) (p : Draft z v ps h i r) :
    (z.body v ps h).lookup i = some r := by
  rw [Window.body,Finmap.lookup_erase_ne p.other]
  apply ext
  intro j
  by_cases l : j = 8 ∧ i ∈ (z.edges v ps).map Prod.snd
  · obtain ⟨rfl,m⟩ := l
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp m
    rw [p.prev e n rfl];exact (a.links n).2
  by_cases k : j = 9 ∧ i ∈ (z.edges v ps).map Prod.fst
  · obtain ⟨rfl,m⟩ := k
    obtain ⟨e,n,rfl⟩ := List.mem_map.mp m
    rw [p.next e n rfl];exact (a.links n).1
  have keep := p.saved j (not_and.mp l) (not_and.mp k)
  refine (keep.sew (es:=z.edges v ps) ?_).keep (.inl p.other)
  intro e m
  exact ⟨or_iff_not_imp_right.mpr (fun j9 eq => k ⟨not_not.mp j9,eq.symm ▸ List.mem_map_of_mem m⟩),
    or_iff_not_imp_right.mpr (fun j8 eq => l ⟨not_not.mp j8,eq.symm ▸ List.mem_map_of_mem m⟩)⟩

def Window.AwayFrom (z : Window) (v : TieBookWrapper.Data) (ps : List Point) (i : ℕ) :=
  i ≠ z.root ∧ ∀ e ∈ z.edges v ps, i ≠ e.1 ∧ i ≠ e.2

theorem unaffected (free : z.AwayFrom v ps i) :
    (z.body v ps h).lookup i = h.lookup i := by
  rw [Window.body,Finmap.lookup_erase_ne free.1,Window.heap,
    updField_lookup_ne _ _ (by simpa using Ne.symm free.1)]
  generalize he : z.edges v ps = es
  have off := free.2
  rw [he] at off
  clear he
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨l,k⟩ := off e List.mem_cons_self
    exact (ih (h:=stitch h e) fun _ m => off _ (.tail _ m)).trans (by
      rw [stitch,updField_lookup_ne _ _ (by simpa using Ne.symm k),
        updField_lookup_ne _ _ (by simpa using Ne.symm l)])

theorem mount (a : Ready z v ps h) (head : z.head = r 8)
    (old : ∀ j, j ≠ 8 → Field h z.root j (r j))
    (off : z.root ∉ (z.edges v ps).map Prod.fst) :
    z.heap v ps h = (z.body v ps h).insert z.root r := by
  have read : (z.heap v ps h).lookup z.root = some r := by
    apply ext
    intro j
    by_cases eq : j = 8
    · rw [eq,← head]
      exact Field.set _ (by rw [domain];exact a.root) _ _
    refine ((old _ eq).sew (es:=z.edges v ps) ?_).keep (.inr eq)
    exact fun _ m => ⟨.inl (fun e => off (e.symm ▸ List.mem_map_of_mem m)),.inr eq⟩
  apply Finmap.ext_lookup
  intro i
  by_cases e : i = z.root
  · rw [e,Finmap.lookup_insert,read]
  rw [Finmap.lookup_insert_of_ne _ e,Window.body,Finmap.lookup_erase_ne e]

end Hull

end DCH.Unified.Merger.DisjointCoreBack
