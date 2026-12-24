module

public import DCH.Parametric.SlotStage

/-! Publish a group of views while preserving a disjoint frame. This
operation also installs the entering singleton at the start of a carry. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

variable {V : Type} {E : ℕ → ℕ} {h g : ℕ} {hp : VerticalHeap V E} {point : ℕ→Point} {tag : Point→ℕ}

def Admits (point : ℕ→Point) (tag : Point→ℕ) (pool : Finset ℕ) (rs : List (View h)) :=
  ∀ r ∈ rs, ∀ p ∈ r.lines, point (tag p)=p ∧ tag p ∈ pool

theorem Admits.part {pool : Finset ℕ} {rs : List (View h)} (yes : Admits point tag pool rs) {ys : List (View h)}
    (sub : ∀ y ∈ ys, y ∈ rs) : Admits point tag pool ys := fun r m => yes r (sub r m)

theorem Admits.inverse {pool : Finset ℕ} {rs : List (View h)} (yes : Admits point tag pool rs) :
    ∀ p ∈ covered rs, point (tag p)=p := by
  intro p m; obtain ⟨r,hr,hp'⟩ := mem_covered.mp m; exact (yes r hr _ hp').1

theorem stage_exchange {g h} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (pool : Finset ℕ) (inj : Set.InjOn point pool) (frame old born : List (View h))
    (w : Stage g hp point tag s pool (payloads (old++frame)))
    (oldSep : separate (old++frame)) (newSep : separate (born++frame))
    (oldAd : Admits point tag pool (old++frame)) (newAd : Admits point tag pool (born++frame)) :
    Stage g hp point tag (transact hp point tag g s (reportHandles tag (payloads old)) (payloads born)).ret pool
      (payloads (born++frame)) := by
  have flip (s : List (View h)) : (payloads (s++frame)).Perm (payloads frame++payloads s) := by
    change ((s++frame).flatMap View.payloads).Perm _; rw [List.flatMap_append]; exact List.perm_append_comm
  have oldOK := (perm_handles tag (flip old)).nodup_iff.mp (frame_nodup oldSep tag point oldAd.inverse)
  have newOK := (perm_handles tag (flip born)).nodup_iff.mp (frame_nodup newSep tag point newAd.inverse)
  have live (i) (m : i ∈ reportHandles tag (payloads old)) : i ∈ pool := by
    obtain ⟨p,inside,e⟩ := frame_member m
    obtain ⟨v,mv,pv⟩ := mem_covered.mp inside
    exact e ▸ (oldAd v (List.mem_append_left _ mv) p pv).2
  have allow (r) (m : r ∈ payloads born) (a) (ma : a ∈ r.arcs) : tag a.point ∈ pool := by
    obtain ⟨v,hv,raw⟩ := List.mem_flatMap.mp m
    exact view_allow v tag pool (fun p mp => (newAd v (List.mem_append_left _ hv) p mp).2) r raw a ma
  have geom (r) (m : r ∈ payloads born) : ∃ S, r.Good S := by
    obtain ⟨v,_,raw⟩ := List.mem_flatMap.mp m
    exact ⟨v.lines,view_good v r raw⟩
  exact (Stage.replace hg (payloads frame) (payloads old) (payloads born) (w.congr (fun _ => (flip old).mem_iff))
    inj oldOK newOK live allow geom).congr (fun _ => (flip born).mem_iff.symm)

def publishAll (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ) (s : Mutable V) :
    List Promotion → TimeM ℕ (Mutable V)
  | [] => ⟨s,1⟩
  | p::ps =>
    let first := Maintenance.promotion g hp point tag s p
    let next := publishAll hp point tag g first.ret ps
    ⟨next.ret,first.time+next.time+1⟩

end DCH.Parametric.Outer.Catalog
