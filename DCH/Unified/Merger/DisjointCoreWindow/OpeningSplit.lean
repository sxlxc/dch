module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningOwnership
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {x : Data} {z y : SiteData} {h g k f : Heap}
  {zs ys : List SiteData} {a b : Finset ℕ} {d : Bool} {m n : ℕ} {table : ℕ → Cursor.Ends}

theorem Effect.partition (log : Effect h g zs a) (part : Split h k f)
    (inside : ∀ i ∈ zs.flatMap SiteData.ids, i ∈ k) :
    ∃ u, Split g u f ∧ Effect k u zs a := by
  have sub : CertRefine.Seed.Contains f g := by
    intro i r lk
    have hit := Finmap.mem_of_lookup_eq_some lk
    rw [log.keep i (fun m => part.sep _ (inside i m) hit),part.eq,
      Finmap.lookup_union_right (fun m => part.sep _ m hit),lk]
  obtain ⟨u,sp,away⟩ := DisjointCoreFront.separate sub
  have fix (i) (same : g.lookup i = h.lookup i) : u.lookup i = k.lookup i := by
    by_cases mem : i ∈ f
    · rw [Finmap.lookup_eq_none.mpr (sp.sep i mem),
        Finmap.lookup_eq_none.mpr (show i ∉ k from fun m => part.sep i m mem)]
    rw [away _ (by rwa [Finmap.mem_keys]),same,part.eq,rows_union_comm part.sep,
      Finmap.lookup_union_right mem]
  refine ⟨u,⟨sp.eq.trans (rows_union_comm sp.sep),rows_disjoint_comm sp.sep⟩,?_,
    fun i off => fix i (log.keep _ off),fun i hit =>
      ⟨inside _ (log.owned i hit).2,(log.owned i hit).2⟩,
    fun i off ng => fix i (log.fixed i off ng)⟩
  have dom := log.domain
  rw [sp.eq,part.eq,Finmap.keys_union,Finmap.keys_union] at dom
  ext i
  by_cases mem : i ∈ f
  · simp [show i ∉ u.keys by rw [Finmap.mem_keys];exact sp.sep i mem,
      show i ∉ k.keys by rw [Finmap.mem_keys];exact fun m => part.sep i m mem]
  simpa [show i ∉ f.keys by rwa [Finmap.mem_keys]] using Finset.ext_iff.mp dom i

theorem Effect.count (log : Effect s.heap t.heap zs a) :
    t.size + a.card = s.size := by
  have sub : a ⊆ s.heap.keys := fun i m => Finmap.mem_keys.mpr (log.owned i m).1
  rw [Store.size,Store.size,log.domain,Finset.card_sdiff_of_subset sub,
    Nat.sub_add_cancel (Finset.card_le_card sub)]

theorem Batch.owned (batch : Batch h table n zs ys m a)
    (log : Effect k g zs a) (inside : ∀ i ∈ zs.flatMap SiteData.ids, i ∈ k)
    (nd : (zs.flatMap SiteData.ids).Nodup) :
    ∀ i, i ∈ g ↔ (i ∈ k ∧ i ∉ zs.flatMap SiteData.ids) ∨ i ∈ ys.flatMap SiteData.ids := by
  intro i
  rw [← Finmap.mem_keys,log.domain,Finset.mem_sdiff,Finmap.mem_keys,(batch.exact nd).2]
  have subset := inside i
  have off : i ∈ a → i ∈ zs.flatMap SiteData.ids := fun m => (log.owned i m).2
  tauto

open CutList SideQueue RetireQueue
variable {v q : Mem} {data : Data} {r : ℕ} {b flip : Bool} {I J : Inputs}
  {K G : Finset Point} {p : Point} {xs : List Point} {u u' : Name} {an : Anchors} {lo hi : Loc}

theorem frame_inside (out : GuardedEdit r I J K G b flip p xs u u' f x data an lo hi zs v q s)
    (rows : WindowQueue.Rows k (side zs (!b)))
    (live : ∀ z ∈ side zs (!b), ClosedSite x k z) :
    ∀ i ∈ (side zs (!b)).flatMap SiteData.ids, i ∈ k := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.routed.result
  have plain (z) (m : z ∈ side zs (!b)) : z.owner = none ∧ ClosedSite x k z := by
    refine ⟨?_,live z m⟩
    obtain ⟨y,my,_,rfl⟩ := mem_side.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (route.order.subset my)
    rfl
  obtain ⟨_,frag,_⟩ := queue_fragment rows out.queue.1.unique plain
  intro i hit
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp ((frag.mem _).mpr hit)
  exact Finmap.mem_of_lookup_eq_some (frag.read _ _ lk)

end DCH.Unified.Merger.DisjointCoreWindow.Opening
