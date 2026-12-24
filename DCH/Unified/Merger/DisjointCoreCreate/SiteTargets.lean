module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteRefs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split leftRead rightRead)
namespace Log

variable {x : Data} {I : Inputs} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {w : Word} {n : Option ℕ} {o : OwnerRec}

variable {i a : ℕ} {r : Row} {j : Fin 10}

theorem ownerPtr (m : z ∈ x.both) (ok : Bridge.OwnerAt x z o) (inc : x.hull ⊆ x.all)
    (i) : Ref x (ownerRow o z.addr false i) := by
  obtain ⟨l,r,p,q⟩ := ok.members inc
  intro a ptr
  fin_cases i <;> simp [ownerRow,TieBookWrapper.bit] at ptr
  · exact ptr ▸ (refs l).2.2
  · exact ptr ▸ (refs r).2.2
  · exact ptr ▸ (refs p).2.2
  · exact ptr ▸ (refs q).2.2
  exact ptr ▸ siteAddr m

theorem storePtr (m : z ∈ x.both) (ok : Facts x b h z)
    (mem : i ∈ z.storage.keys) (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds := by
  obtain ⟨q,k⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain rfl := Option.some.inj (lk.symm.trans (ok.storage _ _ k))
  rcases ok.tree.reach _ _ k _ _ ptr with hit|⟨v,e⟩
  · exact siteIds m (by simp [SiteData.ids,hit])
  obtain ⟨r,keys⟩ := ok.keys
  rw [SiteData.entries,keys,Payload.entries] at e
  obtain ⟨u,n,eq⟩ := List.mem_map.mp e
  have addr := Word.ptr.inj (congrArg Prod.snd eq)
  exact addr ▸ (refs (inAll (ok.sub.subset n))).2.1

theorem headerPtr (m : z ∈ x.both) (ok : Facts x b h z) {p q : Word}
    (l : Ref x p) (u : Ref x q) (i) : Ref x (siteRow z p q .nil .nil .nil i) := by
  intro a ptr
  fin_cases i <;> simp [siteRow,SiteData.flags] at ptr
  · exact l _ ptr
  · exact u _ ptr
  · exact siteIds m (by simp [SiteData.ids,ptr])
  · exact siteIds m (by simp [SiteData.ids,ptr])
  · exact siteIds m (by simp [SiteData.ids,ok.tree.head _ ptr])
  obtain ⟨o,n,e⟩ := Option.map_eq_some_iff.mp (opt_eq ptr)
  exact siteIds m (by simp [SiteData.ids,n,e])

theorem targets (files : Files x h) (inc : x.hull ⊆ x.all)
    (m : z ∈ x.both) (n : i ∈ z.ids) (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds := by
  have via {q : Row} (rd : h.lookup i = some q) (p : Ref x (q j)) : a ∈ x.bodyIds :=
    p _ ((Option.some.inj (rd.symm.trans lk)).symm ▸ ptr)
  obtain ⟨d,mem⟩ := group m
  have ok := files.facts _ _ mem
  simp [SiteData.ids] at n
  rcases n with rfl|rfl|rfl|⟨l,e,rfl⟩|⟨l,e,rfl⟩|⟨o,e,rfl⟩|n
  · obtain ⟨k,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨_,st,sub⟩ := files.stack d
    exact via (headers st sub k hi) (headerPtr m ok (ref_prev (siteAddrs x d) _)
      (ref_next (siteAddrs x d) _) _)
  · exact via ok.low.2.1 (boundPtr ok.low (fun l e =>
      siteIds m (by change z.lo.line = some l at e;simp [SiteData.ids,e])) _)
  · exact via ok.high.2.1 (boundPtr ok.high (fun l e =>
      siteIds m (by change z.hi.line = some l at e;simp [SiteData.ids,e])) _)
  · obtain ⟨p,q,rd,u,w⟩ := ok.low.2.2 _ e
    exact via rd (linePtr p q u w _)
  · obtain ⟨p,q,rd,u,w⟩ := ok.high.2.2 _ e
    exact via rd (linePtr p q u w _)
  · obtain ⟨rd,at_⟩ := ok.owner _ e
    exact via rd (ownerPtr m at_ inc _)
  exact storePtr m ok n lk ptr

end Log
end DCH.Unified.Merger.DisjointCoreCreate
