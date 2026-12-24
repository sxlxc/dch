module

public import DCH.IntervalTree.DiscardCost
import Mathlib.Tactic

/-! The ghost placement following a real publication is legal. Its
retained set is read from resident owners and its protected spans from
the actual node extremes and published active intervals. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Ledger
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem transaction_guard {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (gone : List ℕ) (born : List Payload) (old : ∀ i ∈ gone,i ∈ pool)
    (allow : ∀ r ∈ born,∀ a ∈ r.arcs, tag a.point ∈ pool)
    (oldS : Finset Point) (bs : Finset (Finset Point)) {h} (part : ∀ B,Maintained.Partition B h)
    (prior : bs.biUnion id⊆oldS) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (issued : ∀ r ∈ born,r ∈ catalogs (catalogsOf bs part)) :
    let out := (transact hp point tag g s gone born).ret
    ∀ B, Published out B tag (catalogs (catalogsOf bs part)) →
      Outer.PopulationGeometry (⟨bs,held oldS tag s,fun p => pledge s A (tag p)⟩ : Population)
        (.place (held (bs.biUnion id) tag out) (fun p => pledge out B (tag p))) := by
  let out := (transact hp point tag g s gone born).ret
  let mid := (keys hp g point s (endpointStream born)).ret
  let es := retiredRows gone++born.flatMap (resolve mid tag)
  dsimp only
  intro B pub
  apply placement_guard point tag oldS bs part s out A B (fun p hp => prior hp) ticket apart
  intro p missing
  have new_ : tag p ∉ reportHandles tag born := by
    intro h; obtain ⟨q,r,hr,a,ha,idx,fields⟩ := mem_reportHandles.mp h
    exact missing (mem_reportHandles.mpr ⟨q,r,issued r hr,a,ha,idx,fields⟩)
  have geo (r) (hr : r ∈ born) : ∃ S,r.Good S := by
    obtain ⟨S,_,v,_⟩ := (catalogs_spec bs part).1 r (issued r hr); exact ⟨S,v⟩
  have preserved := transact_pledge hg hp point tag s v pool scope inj gone born old allow geo (tag p) new_
  have hidden : out.db.links.canonical.owner (tag p)=none := by
    by_contra ne; obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
    have found := (pub (tag p) (out.bounds (tag p), B (tag p))).mp (by change readRecord out.db.links.canonical.owner out.bounds B _=_; simp [readRecord,hu])
    exact missing (mem_reportHandles.mpr ⟨_,found⟩)
  change Kept s out A (afterActivity A es) (tag p) at preserved
  intro kept; exact ⟨(preserved kept).1,by simpa only [pledge,hidden,ite_true] using (preserved kept).2⟩

end DCH.IntervalTree.Maintenance
