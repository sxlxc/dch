module

public import DCH.Parametric.LiftJournal
public import DCH.Parametric.LiftPatch
import Mathlib.Tactic

/-! Comparison of original and lifted primary frames. Equal rank slots
need only agree on their represented line sets and ordered chunk
sequences. The caller can discover a valid lifted deletion handle by
the proved owner table, irrespective of internal merger locators. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic Tournament ChainTree IntervalTree
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

structure Frames (f : Point≃Point) (a b : Frame hs A j) : Prop where
  count : b.epoch.count=a.epoch.count
  lines : b.epoch.lines=a.epoch.lines.image f
  ranks : b.epoch.head.ranks=a.epoch.head.ranks
  free : b.epoch.head.free=a.epoch.head.free
  sets : ∀ i,(b.epoch.head.blocks.get i).lines=(a.epoch.head.blocks.get i).lines.image f
  trees : ∀ i,Trees f (a.chunks.get i) (b.chunks.get i)
  fresh : b.fresh=a.fresh

theorem empty_frames (f : Point≃Point) (base : ℕ) : Frames f (Frame.empty hs A j base) (Frame.empty hs A j base) := by
  refine ⟨rfl,?_,rfl,rfl,?_,?_,rfl⟩
  · exact (Finset.image_empty (f:=f)).symm
  · intro i
    change ((Cache.filled (BlockState.primary hs).empty _).get i).lines=_
    rw [Cache.get_filled]
    change (BlockState.primary hs).lines (BlockState.primary hs).empty=((BlockState.primary hs).lines ((Cache.filled (BlockState.primary hs).empty _).get i)).image f
    rw [Cache.get_filled,(BlockState.primary hs).empty_set,Finset.image_empty]
  · intro i;change Trees f ((Cache.filled none _).get i) ((Cache.filled none _).get i)
    rw [Cache.get_filled];rfl

theorem slot_subset (a : Frame hs A j) (i) : (a.epoch.head.blocks.get i).lines⊆a.epoch.lines := by
  intro p hp
  obtain ⟨k,c,look,_,alive,eq⟩ := (a.epoch.valid.2.2.points i p).1 hp
  exact eq ▸ deleted_live _ c k look alive

theorem Frames.cell {f : Point≃Point} {a b : Frame hs A j} (rel : Frames f a b) (i : Address) (c : Cell (epochHeight j))
    (lookup : a.epoch.head.directory.cells i=some c) (alive : c.live=true) :
    ∃ k d, b.epoch.head.directory.cells k=some d ∧ d.live=true ∧ d.slot=c.slot ∧ d.line=f c.line := by
  have old := (a.epoch.valid.2.2.points c.slot c.line).2 ⟨i,c,lookup,rfl,alive,rfl⟩
  have new_ : f c.line∈(b.epoch.head.blocks.get c.slot).lines := rel.sets _ ▸ Finset.mem_image_of_mem _ old
  obtain ⟨k,d,h,x,l,p⟩ := (b.epoch.valid.2.2.points c.slot _).1 new_
  exact ⟨k,d,h,l,x,p⟩

theorem add_apart (a : Frame hs A j) (p : Point) (fresh : p∉a.epoch.lines) :
    let P := BlockState.primary hs
    Apart P ((P.singleton p).ret::(rankData a.epoch.head.blocks.get a.epoch.head.ranks).flatten) := by
  let P := BlockState.primary hs
  apply List.pairwise_cons.mpr;refine ⟨?_,a.epoch.valid.1.apart⟩
  intro k mk;rw [P.leaf_set,Finset.disjoint_singleton_left]
  exact fun m => fresh ((mem_blockUnion ..).mpr ⟨k,mk,m⟩)

theorem insertion_shape {dep} (head : Head rep dep) (g : ℕ) (p : Point) (ins : Insertion rep dep)
    (done : (head.insert hs g p).ret=some ins) :
    let P := BlockState.primary hs
    let r := journal hs g 0 (P.singleton p).ret (rankData head.blocks.get head.ranks)
    let plan_ := plan g head.ranks
    ∃ dest free,plan_.retired++head.free=dest::free ∧ ins.head.ranks=plan_.finish dest ∧ ins.head.free=free ∧
      ins.births=r.steps ∧ ∀ i,ins.head.blocks.get i =
        if i=dest then r.final else if i∈plan_.retired then P.empty else head.blocks.get i := by
  let P := BlockState.primary hs
  obtain ⟨pl,final,steps,_⟩ := readJournal_ok hs g 0 head.blocks (P.singleton p).ret head.ranks
  dsimp only [P] at pl final steps
  cases pool : (plan g head.ranks).retired++head.free with
  | nil => simp only [Head.insert,pl,pool,reduceCtorEq] at done
  | cons d ds =>
    simp only [Head.insert,pl,pool,Option.some.injEq] at done
    subst ins
    exact ⟨d,ds,pool,rfl,rfl,steps,fun i => ((Layer.putBlock_spec P _ _ _ _).1 i).trans (by rw [final])⟩

theorem catalogue_shape {dep} (s : Store rep dep) (g h : ℕ) (p : Point) (z : Added rep dep)
    (done : (s.add hs g h p).ret=some z) (dest : Tournament.Route dep) (free : List (Tournament.Route dep))
    (chosen : (plan g s.head.ranks).retired++s.head.free=dest::free) :
    let one := (build s.fresh h [p]).ret
    let pub := publish h s.chunks one.next one.tree s.head.ranks z.primary.births
    ∀ i, z.store.chunks.get i=if i=dest then pub.tree else if i∈(plan g s.head.ranks).retired then none else s.chunks.get i := by
  have origin := (add_origin hs s g h p z done).1
  simp only [Store.add,origin,chosen,Option.some.injEq] at done
  exact done ▸ (putCatalog_ok ..).1

theorem erase_free (a : Frame hs A j) (i : Address) (c : Cell (epochHeight j))
    (lookup : a.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D) :
    (a.erase i c lookup alive big mon).after.epoch.head.free=a.epoch.head.free := by
  let z := a.erase i c lookup alive big mon
  obtain ⟨head,ident,_⟩ := remove_origin hs a.store (rankBudget j) a.epoch.valid.2.2 i z.data z.returned
  have eq : z.data.primary.head=z.after.epoch.head := ident.trans (congrArg Store.head z.updated)
  have recover {dep} (h : Head rep dep) (owns : h.Owned) (i) (d : Deletion rep dep) (ret : (h.erase hs owns i).ret=some d) :
      d.head.free=h.free := by
    unfold Head.erase at ret
    split at ret
    · contradiction
    · split at ret
      · exact (congrArg (fun z : Deletion rep dep => z.head.free) (Option.some.inj ret)).symm
      · contradiction
  exact (congrArg Head.free eq).symm.trans (recover _ _ _ _ head)

end DCH.Parametric.Outer.Catalog.Lifted
