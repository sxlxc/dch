module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing
namespace WindowQueue

variable {x : Data} {r : ℕ} {h g k w : Heap} {z : SiteData} {o : OwnerRec}
  {lo p hi : Loc} {t : Params} {J : Inputs} {a tab : IncidentTable} {dead : Finset ℕ}

theorem site_inj (graph : Graph x r h) {y : SiteData} (m : z ∈ x.both) (n : y ∈ x.both)
    (eq : z.addr = y.addr) : z = y := by
  have nd := ArchivePath.unique graph
  rw [both_eq] at nd
  exact List.inj_on_of_nodup_map nd m n eq

theorem owned_damage (graph : Graph x r h) (cert : Certificate t J x)
    (m : z ∈ x.both) (own : z.owner = some o) (sel : relevant x lo p hi z.addr) :
    o ∈ damageOwners x lo p hi := by
  obtain ⟨d,n⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  obtain ⟨_,_,_,_,_,_,_,l,u,_⟩ := (cert.directions d).crossings _ n _ own
  have left : z.lo.kind = .equality := l.1
  have right : z.hi.kind = .equality := u.1
  have origin {y : SiteData} {v : Loc} (my : y ∈ x.both)
      (hit : OriginAt y true v ∨ OriginAt y false v) (eq : z.addr = y.addr) : False := by
    obtain rfl := site_inj graph m my eq
    simp [OriginAt,SiteData.endAt,left,right] at hit
  have miss {b : Bool} {edge : Loc → Loc → Prop} (hit : z.addr ∈ hitList (x.archive b) edge) :
      False := by
    obtain ⟨y,my,eq,a⟩ := mem_hitList.mp hit
    have both : y ∈ x.both := by cases b <;> simp [Data.both,my]
    obtain rfl := site_inj graph m both eq
    simp [BoundRec.hits,left,right] at a
  rcases sel with ⟨y,my,k,mk,dm,eq⟩|w|c|e
  · obtain rfl := site_inj graph m my eq
    obtain rfl := Option.some.inj (own.symm.trans mk)
    exact dm
  · rcases w with ⟨_,my,a,b⟩|⟨_,a⟩|⟨_,_,a⟩
    · exact (origin my a b).elim
    all_goals exact (miss a).elim
  · rcases c with ⟨_,my,a,b⟩|a|⟨_,_,a⟩
    · exact (origin my a b).elim
    all_goals exact (miss a).elim
  rcases e with ⟨_,my,a,b⟩|⟨_,a⟩|⟨_,_,a⟩
  · exact (origin my a b).elim
  all_goals exact (miss a).elim

theorem unowned_row (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : z ∈ x.both) (gone : ∀ o, z.owner = some o → o.addr ∈ dead) :
    ∃ l u, k.lookup z.addr = some (siteRow (unowned z) l u) := by
  cases own : z.owner with
  | some o =>
    simpa [Pruned,gone o own] using ((log.state live).sites _ m _ own).1
  | none =>
    obtain ⟨l,u,lk⟩ := (site_old live.graph m).1
    have eq : unowned z = z := by cases z; simp_all only [unowned]
    rw [eq]
    refine ⟨l,u,?_⟩
    induction log with
    | start =>
      exact Placement.internal live.graph live.placed
        (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) lk
    | @add k tab d y o prev n e _ ih =>
      have ne : z.addr ≠ o.addr := by
        intro eq
        rw [eq,(owner_access live.graph n e).2.1] at lk
        have := congrFun (Option.some.inj lk) 6
        change Word.nil = Word.scalar _ at this
        contradiction
      have diff : y.addr ≠ z.addr := by
        intro same
        obtain rfl := site_inj live.graph n m same
        simp [e] at own
      rw [retire,Finmap.lookup_erase_ne ne,updField_lookup_ne _ _ (mt Option.some.inj diff),
        eraseIndex_keep live.graph (prev.fresh live)
          (List.mem_filterMap.mpr ⟨y,n,e⟩ : o ∈ owners x) k _ (Finmap.mem_of_lookup_eq_some lk)]
      exact ih (by simp [own])

end WindowQueue

end DCH.Unified.Merger.DisjointCoreWindow
