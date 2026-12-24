module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteTargets
public import DCH.Unified.Merger.DisjointCore.Representation
import Mathlib.Tactic

/-! Reference closure of both site archives under arbitrary protected colorings, including charged joined trees. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

variable {a : ℕ} {j : Fin 10}
open Log (siteIds siteAddrs)

theorem handle_live (res : Resident x h d) (m : z ∈ x.archive d) {i : ℕ}
    (eq : z.handle = .ptr i) : i ∈ z.storage.keys := by
  obtain ⟨_,_,⟨c,tree⟩,_⟩ := res.trees _ m
  rcases tree with ⟨nil,_⟩|⟨_,_,_,_,⟨j,hd,_,e⟩,_⟩
  · rw [nil] at eq
    contradiction
  obtain rfl := Word.ptr.inj (eq.symm.trans hd)
  rw [e,keys_insert_eq]
  exact Finset.mem_insert_self _ _

theorem header (res : Resident x h d) (m : z ∈ x.archive d) {p q : Word}
    (l : Ref x p) (u : Ref x q) (i) : Ref x (siteRow z p q .nil .nil .nil i) := by
  intro a ptr
  have mz := Log.both m
  fin_cases i <;> simp [siteRow,SiteData.flags] at ptr
  · exact l _ ptr
  · exact u _ ptr
  · exact siteIds mz (by simp [SiteData.ids,ptr])
  · exact siteIds mz (by simp [SiteData.ids,ptr])
  · exact siteIds mz (by simp [SiteData.ids,handle_live res m ptr])
  obtain ⟨o,n,e⟩ := Option.map_eq_some_iff.mp (opt_eq ptr)
  exact siteIds mz (by simp [SiteData.ids,n,e])

theorem stored_ref (idx : x.SiteIndex) (res : Resident x h d) (m : z ∈ x.archive d)
    (n : i ∈ z.storage.keys) (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds := by
  obtain ⟨r',rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp n)
  obtain ⟨sub,_,_,inside,_⟩ := res.trees _ m
  cases Option.some.inj (lk.symm.trans (inside _ _ rd))
  rcases idx.targets d z m _ _ rd _ _ ptr with e|⟨v,at_⟩
  · exact siteIds (Log.both m) (by simp [SiteData.ids,e])
  have cache : Word.ptr a ∈ z.inner.map (fun v => Word.ptr v.cache) :=
    List.of_mem_zip at_ |>.2
  obtain ⟨u,mv,p⟩ := List.mem_map.mp cache
  exact (Word.ptr.inj p) ▸ (refs (inAll (sub.subset mv))).2.1

theorem archive_refs (res : ∀ d, Resident x h d) (idx : x.SiteIndex)
    (partners : ∀ z ∈ x.both, ∀ o ∈ z.owner, Bridge.OwnerAt x z o)
    (inc : x.hull ⊆ x.all)
    (m : z ∈ x.both) (n : i ∈ z.ids) (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds := by
  have via {q : Row} (rd : h.lookup i = some q) (p : Ref x (q j)) : a ∈ x.bodyIds :=
    p _ ((Option.some.inj (rd.symm.trans lk)).symm ▸ ptr)
  obtain ⟨d,mem⟩ := Log.group m
  have old := mem
  obtain ⟨num,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  let z := (x.archive d)[num]
  obtain ⟨hd,lo,right,_,owner⟩ := (res d).rows num hi
  simp [SiteData.ids] at n
  rcases n with rfl|rfl|rfl|⟨l,e,rfl⟩|⟨l,e,rfl⟩|⟨o,e,rfl⟩|n
  · exact via hd (header (res d) old (ref_prev (siteAddrs x d) _)
      (ref_next (siteAddrs x d) _) _)
  · exact via lo.2.1 (Log.boundPtr lo (fun l e =>
      siteIds m (by change z.lo.line = some l at e;unfold z at e;simp [SiteData.ids,e])) _)
  · exact via right.2.1 (Log.boundPtr right (fun l e =>
      siteIds m (by change z.hi.line = some l at e;unfold z at e;simp [SiteData.ids,e])) _)
  · obtain ⟨p,q,rd,u,w⟩ := lo.2.2 _ e
    exact via rd (Log.linePtr p q u w _)
  · obtain ⟨p,q,rd,u,w⟩ := right.2.2 _ e
    exact via rd (Log.linePtr p q u w _)
  · exact via (owner _ e).1 (Log.ownerPtr m (partners _ m _ e) inc _)
  exact stored_ref idx (res d) old n lk ptr

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
