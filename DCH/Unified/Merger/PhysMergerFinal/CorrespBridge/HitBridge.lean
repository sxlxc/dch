module
public import DCH.Unified.Merger.DisjointCoreBack.HitTransfer
import Mathlib.Data.List.Perm.Subperm

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open DCH.Merger DisjointCore DisjointCoreBack.HitBalance
open scoped Classical

theorem pairs_perm {a b : List SiteData} (perm : a.Perm b) :
    (hitList a anyPair).length = (hitList b anyPair).length :=
  (perm.flatMap_right _).length_eq

theorem pairs_append (a b : List SiteData) :
    (hitList (a ++ b) anyPair).length =
      (hitList a anyPair).length + (hitList b anyPair).length := by
  simp only [hitList,List.flatMap_append,List.length_append]

theorem occupied_filter_add (x : Data) (tab : IncidentTable) (d : Bool) (keep : Finset Slot) :
    (∑ i ∈ (slots x d).filter (· ∈ keep), (entries tab i).read.length) +
      (∑ i ∈ (slots x d).filter (· ∉ keep), (entries tab i).read.length) =
      occupied x tab d :=
  Finset.sum_filter_add_sum_filter_not (slots x d) (· ∈ keep) _

/-- The incident rows in the given slots, with one occurrence for each occupied port. -/
def slotHits (tab : IncidentTable) (is : Finset Slot) : List ℕ :=
  is.toList.flatMap fun i => (entries tab i).read

theorem slotHits_length (tab : IncidentTable) (is : Finset Slot) :
    (slotHits tab is).length = ∑ i ∈ is, (entries tab i).read.length := by
  rw [slotHits,List.length_flatMap,Finset.sum_map_toList]

/-- Each removed incident-row occurrence is retired or moved. Fresh and moved
occurrences are booked together in the updated slots, including repeated addresses. -/
structure HitDelta (old y : Data) (oldTab nextTab : IncidentTable) (d : Bool) where
  retainedArchive : List SiteData
  retiredArchive : List SiteData
  freshArchive : List SiteData
  before : (old.archive (!d)).Perm (retainedArchive ++ retiredArchive)
  after_ : (y.archive (!d)).Perm (retainedArchive ++ freshArchive)
  retainedSlots : Finset Slot
  oldSlots : retainedSlots ⊆ slots old d
  newSlots : retainedSlots ⊆ slots y d
  same : ∀ i ∈ retainedSlots, entries oldTab i = entries nextTab i
  moved : List ℕ
  removed : List.Subperm (slotHits oldTab ((slots old d).filter (· ∉ retainedSlots)))
    (hitList retiredArchive anyPair ++ moved)
  updated : List.Subperm (hitList freshArchive anyPair ++ moved)
    (slotHits nextTab ((slots y d).filter (· ∉ retainedSlots)))

theorem hitBalance_of_local_delta {old y : Data} {oldTab nextTab : IncidentTable}
    {I : Inputs} {K : Finset Point} {u : Point → ℕ}
    (logic : Logical old I K u) (index : HitIndex old oldTab)
    (delta : ∀ d, HitDelta old y oldTab nextTab d) : Complete y nextTab := by
  apply Complete.transfer logic index
  intro d
  let a := delta d
  have oldKeep : (slots old d).filter (· ∈ a.retainedSlots) = a.retainedSlots := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun m => ⟨a.oldSlots m,m⟩⟩
  have newKeep : (slots y d).filter (· ∈ a.retainedSlots) = a.retainedSlots := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun m => ⟨a.newSlots m,m⟩⟩
  have keep : (∑ i ∈ a.retainedSlots, (entries oldTab i).read.length) =
      ∑ i ∈ a.retainedSlots, (entries nextTab i).read.length :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun s : HitSites => s.read.length) (a.same i hi))
  have removed := a.removed.length_le
  have updated := a.updated.length_le
  simp only [slotHits_length,List.length_append] at removed updated
  rw [pairs, pairs, pairs_perm a.before, pairs_perm a.after_, pairs_append, pairs_append,
    ← occupied_filter_add old oldTab d a.retainedSlots, ← occupied_filter_add y nextTab d a.retainedSlots,
    oldKeep,newKeep,keep]
  omega

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
