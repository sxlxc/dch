module

public import DCH.Unified.Merger.PhysMergerImpl.Segment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

open MergerReplace.Search (atAddr front model)

private theorem spine_of_rows {h : Rows 10} {ads : List ℕ}
    (rows : ∀ i < ads.length, ∃ r, h.lookup (atAddr ads i) = some r ∧
      r 4 = (if i+1 = ads.length then .nil else .ptr (atAddr ads (i+1)))) :
    Spine 4 h (front ads) ads := by
  induction ads with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨r,lk,link⟩ := rows 0 (by simp)
    refine ⟨rfl,r,lk,?_⟩
    have eq : r 4 = front as := by
      rw [link]
      cases as <;> rfl
    rw [eq]
    apply ih
    intro i hi
    obtain ⟨v,rd,e⟩ := rows (i+1) (by simp [hi])
    exact ⟨v,rd,by simpa [atAddr] using e⟩

theorem chain_of_stored {h : Rows 10} {xs : List TaggedPoint} {ads : List ℕ} {j : Links}
    (keys : h.keys = ads.toFinset) (nd : ads.Nodup) (len : ads.length = xs.length)
    (hc : PtrChainStored h (atAddr ads) (model xs) j) :
    Bypass.Chain h xs ads := by
  refine ⟨keys,nd,len,spine_of_rows ?_,j,hc⟩
  intro i hi
  rw [len] at hi ⊢
  exact ⟨_,hc.nodeRow i hi,rfl⟩

theorem addr_inj {ads : List ℕ} {xs : List TaggedPoint}
    (nd : ads.Nodup) (len : ads.length = xs.length) :
    ∀ i < (model xs).length, ∀ j < (model xs).length, atAddr ads i = atAddr ads j → i = j := by
  intro i hi j hj eq
  change i < xs.length at hi
  change j < xs.length at hj
  rw [← len] at hi hj
  simp only [atAddr,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at eq
  exact nd.getElem_inj_iff.mp eq

theorem newKeys {ls rs bs : List ℕ} {v : ℕ} {h : Rows 10}
    (keys : h.keys = (ls ++ v :: rs).toFinset) (nd : (ls ++ v :: rs).Nodup)
    (fresh : ∀ a ∈ bs, a ∉ h) (unique : bs.Nodup) :
    (ls ++ bs ++ rs).Nodup ∧ h.keys.erase v ∪ bs.toFinset = (ls ++ bs ++ rs).toFinset := by
  obtain ⟨nl,nvr,sep⟩ := List.nodup_append.mp nd
  obtain ⟨vr,nr⟩ := List.nodup_cons.mp nvr
  have vl : v ∉ ls := fun m => sep v m v List.mem_cons_self rfl
  have away (a) (m : a ∈ bs) : a ∉ ls ∧ a ∉ rs := by
    have k := fresh a m
    rw [← Finmap.mem_keys,keys,List.mem_toFinset,List.mem_append,List.mem_cons] at k
    tauto
  constructor
  · simp only [List.nodup_append,List.mem_append]
    grind
  rw [keys]
  ext a
  simp only [Finset.mem_union,Finset.mem_erase,List.mem_toFinset,List.mem_append,List.mem_cons]
  grind

end Link

end DCH.Unified.Merger.PhysMergerImpl
