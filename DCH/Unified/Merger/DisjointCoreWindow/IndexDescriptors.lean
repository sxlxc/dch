module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexKind
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace Scrubbing
variable {x : Data} {r i : ℕ} {h g k : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {z : SiteData} {b : BoundRec} {l : Line} {row : Row}

theorem site_old (graph : Graph x r h) (m : z ∈ x.both) :
    (∃ p q, h.lookup z.addr = some (siteRow z p q)) ∧
    z.lo.stored x h ∧ z.hi.stored x h := by
  obtain ⟨d,n⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨rd,lo,hi,_⟩ := (graph.resident d).rows i hi
  exact ⟨⟨_,_,rd⟩,lo,hi⟩

theorem header_after (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : z ∈ x.both) :
    ∃ row, k.lookup z.addr = some row ∧ row 2 = .ptr z.lo.addr ∧ row 3 = .ptr z.hi.addr := by
  obtain ⟨p,q,lk⟩ := (site_old live.graph m).1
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

theorem descriptor_after (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : i ∈ x.both.flatMap SiteData.ids) (rd : h.lookup i = some row)
    (a₅ : row 5 = .nil) (a₆ : row 6 = .nil) :
    k.lookup i = some row ∧ tag x tab i = none := by
  have off (z) (n : z ∈ x.both) : i ≠ z.addr := by
    obtain ⟨_,_,lk⟩ := (site_old live.graph n).1
    intro e
    rw [e,lk] at rd
    rw [← Option.some.inj rd] at a₆
    change Word.scalar _ = Word.nil at a₆
    contradiction
  refine ⟨(log.untouched live (Finmap.mem_of_lookup_eq_some rd) ?_ (fun z n _ _ _ => off z n)).trans
    (Placement.internal live.graph live.placed (.inr m) rd),tag_site live log m⟩
  induction log with
  | start => simp
  | add _ n e _ ih =>
    intro q
    rcases Finset.mem_insert.mp q with eq|mem
    · rw [eq,(owner_access live.graph n e).2.1] at rd
      rw [← Option.some.inj rd] at a₅
      change Word.ptr _ = Word.nil at a₅
      contradiction
    exact ih mem

theorem bound_after (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : z ∈ x.both) (e : b ∈ [z.lo,z.hi]) :
    b.vertex ∈ x.all ∧ k.lookup b.addr = some (boundRow b) ∧ tag x tab b.addr = none ∧
    ∀ l ∈ b.line, k.lookup l.addr = some (lineRow l) ∧ tag x tab l.addr = none ∧
      x.hitSource l := by
  have store : b.stored x h := by
    obtain ⟨_,lo,hi⟩ := site_old live.graph m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> assumption
  have mem {i} (n : i ∈ z.ids) := List.mem_flatMap.mpr
    (show ∃ q ∈ x.both, i ∈ q.ids from ⟨z,m,n⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  have bm : b.addr ∈ z.ids := by rcases e with rfl|rfl <;> simp [SiteData.ids]
  obtain ⟨rd,off⟩ := descriptor_after live log (mem bm) store.2.1 rfl rfl
  refine ⟨store.1,rd,off,fun l n => ?_⟩
  have lm : l.addr ∈ z.ids := by
    rcases e with rfl|rfl <;> simp [SiteData.ids,show _ = some l from n]
  obtain ⟨_,_,lk,left,_⟩ := store.2.2 l n
  obtain ⟨read,tagged⟩ := descriptor_after live log (mem lm) lk rfl rfl
  exact ⟨read,tagged,left⟩

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
