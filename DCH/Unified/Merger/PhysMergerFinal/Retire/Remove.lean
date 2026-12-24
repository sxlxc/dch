module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Tree
import Mathlib.Tactic

/-! Exact heap effects of release, independent of the order of addresses in a site. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


structure Deletes (h g : Heap) (ids : List ℕ) : Prop where
  live : ∀ i ∈ ids, i ∈ h
  gone : ∀ i ∈ ids, i ∉ g
  away : ∀ i ∉ ids, g.lookup i = h.lookup i

variable {h f g : Heap} {ids jobs : List ℕ} {i : ℕ}

theorem Deletes.erase (present : i ∈ h) : Deletes h (h.erase i) [i] := by
  refine ⟨by simpa using present,?_,?_⟩
  · intro j mem hit
    exact (Finmap.mem_erase.mp hit).1 (List.mem_singleton.mp mem)
  intro j off
  exact Finmap.lookup_erase_ne (by simpa using off)

theorem Deletes.split (sp : Split h f g) : Deletes h g f.keys.toList := by
  refine ⟨?_,?_,?_⟩
  · intro j mem
    rw [sp.eq]
    exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Finset.mem_toList.mp mem)))
  · intro j mem
    exact sp.sep j (Finmap.mem_keys.mp (Finset.mem_toList.mp mem))
  intro j off
  rw [sp.eq,Finmap.lookup_union_right (fun m : j ∈ f => off (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))]

theorem Deletes.outside (a : Deletes h g ids) (off : i ∉ ids) : i ∈ g ↔ i ∈ h := by
  rw [Finmap.mem_iff,Finmap.mem_iff,a.away i off]

theorem Deletes.trans (a : Deletes h f ids) (b : Deletes f g jobs) : Deletes h g (ids ++ jobs) := by
  refine ⟨?_,?_,?_⟩
  · intro j hit
    rcases List.mem_append.mp hit with left|right
    · exact a.live _ left
    exact (a.outside (fun eq => a.gone _ eq (b.live _ right))).mp (b.live _ right)
  · intro j hit hg
    have off := fun m => b.gone j m hg
    exact a.gone _ ((List.mem_append.mp hit).resolve_right off) ((b.outside off).mp hg)
  intro j off
  simp only [List.mem_append,not_or] at off
  exact (b.away j off.2).trans (a.away j off.1)

theorem Deletes.congr (a : Deletes h g ids) (eq : ∀ i, i ∈ ids ↔ i ∈ jobs) :
    Deletes h g jobs := by
  exact ⟨fun j m => a.live _ ((eq j).mpr m),fun j m => a.gone _ ((eq j).mpr m),
    fun j off => a.away _ (mt (eq j).mp off)⟩

def boundIds (d : BoundRec) := (d.line.map Line.addr).toList ++ [d.addr]
def order (z : SiteData) := z.storage.keys.toList ++ boundIds z.lo ++ boundIds z.hi ++ [z.addr]

variable {z : SiteData}

theorem order_mem (plain : z.owner = none) (j : ℕ) : j ∈ order z ↔ j ∈ z.ids := by
  simp only [order,boundIds,SiteData.ids,plain,Option.map_none,Option.toList_none,
    List.mem_append,List.mem_cons,List.not_mem_nil]
  tauto

theorem order_nodup (plain : z.owner = none) (nd : z.ids.Nodup) : (order z).Nodup := by
  have sets : (order z).toFinset = z.ids.toFinset := by
    ext j
    simp only [List.mem_toFinset,order_mem plain]
  change (↑(order z) : Multiset ℕ).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  change (order z).toFinset.card = (order z).length
  rw [sets,List.toFinset_card_of_nodup nd]
  simp [order,boundIds,SiteData.ids,plain]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
