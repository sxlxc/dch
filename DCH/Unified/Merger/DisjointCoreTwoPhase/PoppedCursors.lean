module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningBracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open Historical Overlay PerturbCmp Direct Filter Dispatch
open scoped Classical

variable {s u : State} {z : SiteData} {xs : List SiteData} {d : WindowData} {x : Data}
    {p q l r w : Word} {f g : Heap} {root : ℕ} {I J G old K side pivot L flip extra}

theorem WindowPartition.popped_live (part : WindowPartition s d x root g (z::xs))
    (pop : Popped (Phase.ready s w) u z p q l r w) (split : Split u.heap z.storage f)
    (b : Bool) : Live x (f.erase z.addr) b := by
  obtain ⟨_,_,sp,dir,_,nd,lanes,_⟩ := part.layout
  apply HeaderFrame.live (lanes b) (d:=d) (root:=root)
  intro i m row lk
  have ne : i ≠ z.addr := (List.nodup_append.mp nd).2.2 _ m _ (by simp [Phase.ids_eq])
  have off : i ∉ z.storage := by
    intro mem
    apply (List.nodup_append.mp nd).2.2 _ m _ _ rfl
    rw [List.flatMap_cons,Phase.ids_eq]
    exact List.mem_append_left _ (.tail _ (.tail _ (.tail _
      (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr mem))))))
  have found : u.heap.lookup i = some row := by
    rw [pop.heap,Finmap.lookup_insert_of_ne _ ne]
    exact sp.read ((swapSplit dir).read lk)
  rw [split.eq,Finmap.lookup_union_right off] at found
  rwa [Finmap.lookup_erase_ne ne]

private theorem first_pair {α : Type} {R : α → SiteData → Prop} {bands}
    (rel : List.Forall₂ R bands (z::xs)) : ∃ a ∈ bands, R a z := by
  cases rel with
  | cons h => exact ⟨_,List.mem_cons_self,h⟩

/-- At a non-inverted opening the geometry fixes both inherited cursors.
The two paths survive detaching the popped site and the entire splitter. -/
theorem TwoPhaseInput.popped_cursors
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (hd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (pop : Popped (Phase.ready s w) u z p q l r w) (split : Split u.heap z.storage f)
    (lo : z.lo.kind ≠ .inverted) (hi : z.hi.kind ≠ .inverted) :
    ∃ ls rs, Cursors (f.erase z.addr) l r ls rs ∧ ls.length = rs.length := by
  obtain ⟨x,root,caller,lane,part,geo⟩ := input.geometry
  obtain ⟨τ,chains,win⟩ := (input.chains.and geo).exists
  obtain ⟨a,eq⟩ := win
  obtain ⟨band,m,_,stops⟩ := first_pair a.aligned
  have live := part.popped_live pop split (!side)
  have chain := chains (!side)
  rw [← lane] at chain
  have cur := stops.bracket chain (a.model.band_span m) live lo hi
  rw [eq,field,field,hd] at cur
  exact cur

theorem TwoPhaseInput.probe_cursors
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (lo : z.lo.kind ≠ .inverted) (hi : z.hi.kind ≠ .inverted) :
    ∃ p q l r w f, w = front (xs.map SiteData.addr) ∧
      s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      ∀ u, Popped (Phase.ready s w) u z p q l r w →
        ProbeFrame u (d.lane z.polarity) z p q l r w f ∧
        ∃ ls rs, Cursors (f.erase z.addr) l r ls rs ∧ ls.length = rs.length := by
  obtain ⟨p,q,l,r,w,f,eq,hd,frame⟩ := input.probe_frame
  exact ⟨p,q,l,r,w,f,eq,hd,fun u pop => ⟨frame u pop,
    input.popped_cursors hd pop (frame u pop).split lo hi⟩⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
