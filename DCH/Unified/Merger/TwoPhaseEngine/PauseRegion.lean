module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine Archive
open TieBookWrapper (Heap Split)
open scoped Classical

variable {s t : State} {f : Heap} {xs : List ℕ} {z y : SiteData} {w : Word}

private theorem reorder {g : Heap} (a : Region f g (z.ids ++ xs)) :
    Region f g (z.storage.keys.toList ++ ((z.addr :: descriptors z) ++ xs)) := by
  rw [site_parts,List.cons_append,List.append_assoc] at a
  exact Region.swap (xs:=z.addr :: descriptors z) a

theorem Exchange.region (ex : Exchange s t z y w) (live : Region s.heap f (z.ids ++ xs)) :
    Region t.heap f (y.ids ++ xs) ∧ y.addr = z.addr ∧
    (∃ p, t.heap.lookup y.addr = some (siteRow y p (saved s (arg 3)))) ∧
    ∀ i ∈ xs, t.heap.lookup i = s.heap.lookup i := by
  obtain ⟨g,p,q,l,r,root,phi,h,hdr,sp,det,rfl,part⟩ := ex
  let a := suspend z root phi h
  let u := s.heap.insert z.addr (siteRow z p q l r)
  let b := Archive.clean g a (saved s (arg 2)) (saved s (arg 3))
  have ukeys : u.keys = s.heap.keys := by
    unfold u; rw [keys_insert_eq,Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hdr))]
  have old : Region u f (z.ids ++ xs) := by
    apply live.update ukeys
    intro i m
    exact Finmap.lookup_insert_of_ne _ (fun e => live.free _ (List.mem_append_left _
      (by rw [site_parts];exact List.mem_cons_self)) (e ▸ m))
  have core := (reorder old).pop sp
  obtain ⟨head,_,_,keys,away⟩ := clean_fields det root phi h (saved s (arg 2)) (saved s (arg 3))
  have next : Region b f ((z.addr :: descriptors z) ++ xs) := by
    apply core.update keys
    intro i mi
    apply away <;> intro e <;> subst i <;> exact core.free _ (by simp [descriptors,suspend,SiteData.install]) mi
  have out := next.push part
  refine ⟨?_,rfl,⟨_,(swapSplit part).read head⟩,?_⟩
  · rw [site_parts,List.cons_append,List.append_assoc]
    exact out.swap
  intro i m
  have ne (j) (hit : j ∈ z.addr :: descriptors z) : i ≠ j := fun e =>
    (List.nodup_append.mp core.unique).2.2 _ hit _ m e.symm
  have left := ne z.addr List.mem_cons_self
  have lo := ne z.lo.addr (by simp [descriptors])
  have hi := ne z.hi.addr (by simp [descriptors])
  have mem := (core.domain i).mpr (.inl (List.mem_append_right _ m))
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mem
  have read : b.lookup i = some row := (away i left lo hi).trans lk
  have prior : u.lookup i = some row := (swapSplit sp).read lk
  exact ((swapSplit part).read read).trans (prior.symm.trans (Finmap.lookup_insert_of_ne _ left))

end DCH.Unified.Merger.TwoPhaseEngine.Refine
