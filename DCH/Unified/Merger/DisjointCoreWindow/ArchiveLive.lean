module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

def archives (x : Data) : Lists := fun b => (x.archive b).map SiteData.addr
theorem both_eq (x : Data) : both (archives x) = x.both.map SiteData.addr :=
  (List.map_append ..).symm

variable {x : Data} {r : ℕ} {h g k : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {z : SiteData} {p q : Word}

theorem unique (graph : Graph x r h) : (both (archives x)).Nodup := by
  rw [both_eq]
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  generalize x.both = zs at nd ⊢
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨_,rest,sep⟩ := List.nodup_append.mp (show (z.ids ++ zs.flatMap SiteData.ids).Nodup from nd)
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro hit
    obtain ⟨w,m,eq⟩ := List.mem_map.mp hit
    exact sep z.addr (by simp [SiteData.ids]) w.addr
      (List.mem_flatMap.mpr ⟨w,m,by simp [SiteData.ids]⟩) eq.symm

theorem links (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (m : z ∈ x.both) (lk : h.lookup z.addr = some (siteRow z p q)) :
    ∃ row, k.lookup z.addr = some row ∧ row 0 = p ∧ row 1 = q := by
  induction log with
  | start => exact ⟨_,Placement.internal live.graph live.placed
      (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) lk,rfl,rfl⟩
  | @add k tab d w o prev n own _ ih =>
    obtain ⟨row,rd,l,t⟩ := ih
    have ne : z.addr ≠ o.addr := by
      intro e
      rw [e,(owner_access live.graph n own).2.1] at lk
      have := congrFun (Option.some.inj lk) 6
      change Word.nil = Word.scalar _ at this
      contradiction
    have keep := eraseIndex_keep live.graph (prev.fresh live)
      (List.mem_filterMap.mpr ⟨w,n,own⟩ : o ∈ owners x) k _ (Finmap.mem_of_lookup_eq_some lk)
    rw [retire,Finmap.lookup_erase_ne ne]
    by_cases e : w.addr = z.addr
    · rw [e];exact ⟨_,updField_lookup_self _ _ (keep.trans rd),l,t⟩
    exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj e)).trans (keep.trans rd),l,t⟩

theorem of_links {xs : List ℕ} {j : Fin 10}
    (read : ∀ l i r, xs = l ++ i::r → ∃ row, k.lookup i = some row ∧ row j = front r) :
    Walk k j xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    exact ⟨read [] i xs rfl,ih fun l x r eq => read (i::l) x r (by rw [eq];rfl)⟩

theorem of_log (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead) :
    Chains k (archives x) := by
  refine ⟨fun b => ?_,unique live.graph⟩
  have read (l : List ℕ) (i : ℕ) (u : List ℕ) (e : archives x b = l ++ i::u) :
      ∃ row, k.lookup i = some row ∧ row 0 = optPtr l.getLast? ∧ row 1 = front u := by
    have lt : l.length < (x.archive b).length := by
      have len := congrArg List.length e
      simp [archives] at len;omega
    let z := (x.archive b)[l.length]
    have addr : z.addr = i := by
      have hit : (archives x b)[l.length]? = some i := by simp [e]
      simpa [archives,lt,z] using hit
    have m : z ∈ x.both := by
      have n : z ∈ x.archive b := List.getElem_mem lt
      cases b
      · exact List.mem_append_left _ n
      exact List.mem_append_right _ n
    have got := links live log m (((live.graph.resident b).rows _ lt).1)
    change ∃ row, k.lookup z.addr = some row ∧ row 0 = prev (archives x b) l.length ∧
      row 1 = next (archives x b) l.length at got
    rw [addr] at got
    simpa [e,prev,next,List.getElem?_append_right,front,List.head?_eq_getElem?] using got
  constructor
  · apply of_links
    intro l i u e
    obtain ⟨row,lk,_,q⟩ := read l i u e;exact ⟨row,lk,q⟩
  apply of_links
  intro l i u e
  have rev := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at rev
  obtain ⟨row,lk,p,_⟩ := read _ _ _ rev
  exact ⟨row,lk,by simpa only [List.getLast?_reverse,front] using p⟩

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
