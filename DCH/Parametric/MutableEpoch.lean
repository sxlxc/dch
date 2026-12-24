module

public import DCH.Parametric.StageInsert
public import DCH.Parametric.StageErase
public import DCH.Parametric.StageQuery

/-! An arbitrary-time query epoch with a synchronized outer primary,
chunk store and mutable endpoint tree. The encoding/decoding maps
describe the input line tickets used by the secondary writes. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}

structure Dynamic (hs : Merger.Spec ops rep φ C) (A : Instance H D) (hp : VerticalHeap V E)
    (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) where
  outer : Frame hs A j
  index : Mutable V
  tickets : ∀ p ∈ outer.epoch.lines, point (tag p)=p
  staged : Stage (degree j) hp point tag index (outer.epoch.lines.image tag) (payloads (outer.store.views outer.valid))

namespace Dynamic
variable {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

def empty (hs : Merger.Spec ops rep φ C) (A : Instance H D) (hp : VerticalHeap V E)
    (point : ℕ→Point) (tag : Point→ℕ) (j base : ℕ) : Dynamic hs A hp point tag j :=
  ⟨Frame.empty hs A j base,Maintenance.start hp,fun p m => (Finset.notMem_empty p m).elim,Stage.start ..⟩

theorem ticket_inj {S : Finset Point} (decode : ∀ p ∈ S,point (tag p)=p) : Set.InjOn point (S.image tag) := by
  intro i mi k mk e
  obtain ⟨p,mp,rfl⟩ := Finset.mem_image.mp mi
  obtain ⟨q,mq,rfl⟩ := Finset.mem_image.mp mk
  exact congrArg tag ((decode _ mp).symm.trans (e.trans (decode _ mq)))

def insert (s : Dynamic hs A hp point tag j) (p : Point) (large : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1))
    (new_ : p ∉ s.outer.epoch.lines) (ticket : point (tag p)=p) : TimeM ℕ (Dynamic hs A hp point tag j) :=
  let z := s.outer.add p large room new_
  let update := applyAdded hp point tag (degree j) s.index z.data
  ⟨⟨z.after,update.ret,by
      intro q m; rw [z.geometry] at m; exact (Finset.mem_insert.mp m).elim (fun eq => eq ▸ ticket) (s.tickets q),
    by
      let T := Insert.insert p s.outer.epoch.lines
      have decode (q) (m : q ∈ T) : point (tag q)=q := (Finset.mem_insert.mp m).elim (fun e => e ▸ ticket) (s.tickets _)
      have w := s.staged.enlarge (Finset.image_mono tag (Finset.subset_insert p s.outer.epoch.lines))
      have done := stage_insert s.outer p large room new_ hp point tag s.index (T.image tag) (ticket_inj decode)
        (fun q m => ⟨decode q m,Finset.mem_image_of_mem _ m⟩) w
      rw [z.geometry]; exact done⟩,
    (s.outer.store.add hs (degree j) (rankBudget j) p).time+update.time⟩

def erase (s : Dynamic hs A hp point tag j) (i : Address) (c : Cell (epochHeight j))
    (lookup : s.outer.epoch.head.directory.cells i=some c) (alive : c.live=true)
    (big : 256≤j) (mon : Monotone D) : TimeM ℕ (Dynamic hs A hp point tag j) :=
  let z := s.outer.erase i c lookup alive big mon
  let update := applyRemoved hp point tag (degree j) s.index z.data
  ⟨⟨z.after,update.ret,by intro q m; rw [z.geometry] at m; exact s.tickets q (Finset.mem_of_mem_erase m),by
      have inside := deleted_live s.outer.epoch c i lookup alive
      have injection : Set.InjOn tag s.outer.epoch.lines := by
        intro a ma b mb e; exact (s.tickets a ma).symm.trans ((congrArg point e).trans (s.tickets b mb))
      have pool : (s.outer.epoch.lines.erase c.line).image tag=(s.outer.epoch.lines.image tag).erase (tag c.line) := by
        ext a
        simp only [Finset.mem_image,Finset.mem_erase]
        constructor
        · rintro ⟨p,⟨ne,mp⟩,rfl⟩; exact ⟨fun e => ne (injection mp inside e),p,mp,rfl⟩
        · rintro ⟨ne,p,mp,rfl⟩; exact ⟨p,⟨fun e => ne (congrArg tag e),mp⟩,rfl⟩
      rw [z.geometry,pool]
      exact stage_erase s.outer i c lookup alive big mon hp point tag s.index _ (ticket_inj s.tickets)
        (fun q m => ⟨s.tickets q m,Finset.mem_image_of_mem _ m⟩) s.staged⟩,
    (s.outer.store.remove hs (rankBudget j) s.outer.epoch.valid.2.2 i).time+update.time⟩

theorem represented (s : Dynamic hs A hp point tag j) :
    ∃ a, Maintenance.Rep j hp point (family (s.outer.store.views s.outer.valid)) a s.index.toState := by
  apply stage_queries hp point tag s.index _ (frame_separate s.outer)
  · rw [frame_covered]; exact s.tickets
  · rw [frame_covered]; exact s.staged

end Dynamic
end DCH.Parametric.Outer.Catalog
