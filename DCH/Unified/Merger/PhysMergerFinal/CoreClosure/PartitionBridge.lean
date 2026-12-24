module
public import DCH.Unified.Merger.PhysMergerFinal.CoreClosure.SiteFrameBridge
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SiteWrites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CoreClosure
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack SpineBack
open DisjointCoreFront
open SpineCore.Extract
open TieBookWrapper (Heap Split)
open scoped Classical

def protectedAddresses (p : Plan) : Finset ℕ :=
  (nodes p.x false ++ nodes p.x true ++ p.jobs.map Job.box).toFinset

private theorem protected_mem {p : Plan} {i : ℕ} (m : Protected p i) :
    i ∈ protectedAddresses p := by
  rcases m with ⟨b, hit⟩ | hit
  · cases b <;> simp [protectedAddresses, hit]
  · simp [protectedAddresses, hit]

private theorem segmentOutside {l : Segment} {i : ℕ} (off : i ∉ l.writeRows) :
    l.Outside i := by
  have ends : i ∉ l.ends.writeRows := fun m => off (Finset.mem_union_right _ m)
  have endpoints : l.ends.pre ≠ some i ∧ l.ends.post ≠ some i ∧ l.ends.first ≠ some i ∧
      l.ends.last ≠ some i ∧ l.ends.top ≠ some i := by
    simpa [Ends.writeRows] using ends
  have anchor : i ∉ (Anchor.batch l.fresh).map Prod.fst :=
    fun m => off (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr m)))
  have index : i ∉ l.updates.map Reindex.Update.row :=
    fun m => off (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr m)))
  obtain ⟨pre, post, first, last, top⟩ := endpoints
  exact ⟨pre, post, first, last, top, (separate_of_disjoint anchor index).1,
    (separate_of_disjoint anchor index).2⟩

/-- Protect the search nodes and job boxes across slab renewal and the two
site splices. The protected addresses must remain live in each slab's remainder. -/
theorem isolation_of_disjoint {p : Plan}
    (leftApart : Disjoint (protectedAddresses p) p.left.writeRows)
    (rightApart : Disjoint (protectedAddresses p) p.right.writeRows)
    (live : ∀ qs rs h f u b, Bridged p qs rs h → CutInput p.left p.right h f →
      Slab.Result p.left 6 f u → Slab.Ready p.right u b →
      protectedAddresses p ⊆ f.keys ∧ protectedAddresses p ⊆ b.keys)
    (segments : ∀ qs rs g l r, WithCuts p qs rs g → Segment.Ready l g →
      Segment.Ready r (l.result 4 g) → siteArgs l r = siteArgs p.west p.east →
      l.fresh.length + r.fresh.length = p.count →
      Disjoint (protectedAddresses p) l.writeRows ∧ Disjoint (protectedAddresses p) r.writeRows) :
    Isolation p := by
  constructor
  · intro qs rs h f u b bridged input result ready i hi
    obtain ⟨left, right⟩ := live qs rs h f u b bridged input result ready
    have m := protected_mem hi
    exact ⟨slabUntouched_of_disjoint (Finmap.mem_keys.mp (left m))
        (Finset.disjoint_left.mp leftApart m),
      slabUntouched_of_disjoint (Finmap.mem_keys.mp (right m))
        (Finset.disjoint_left.mp rightApart m)⟩
  · intro qs rs g l r cuts left right args count i hi
    obtain ⟨la, ra⟩ := segments qs rs g l r cuts left right args count
    exact ⟨segmentOutside (Finset.disjoint_left.mp la (protected_mem hi)),
      segmentOutside (Finset.disjoint_left.mp ra (protected_mem hi))⟩

theorem partition_of_boxes {p : Plan} {H h f g : Heap}
    (split : Split H h g) (boxes : Hull.Boxes f g p.jobs)
    (nodesLive : ∀ b, ∀ i ∈ nodes p.x b, i ∈ h) : Partition p H h f := by
  have strip_boxes (zs : List Job) (t : Heap) (tape : Hull.Boxes f t zs) :
      strip t zs = f ∧ ∀ i ∈ zs.map Job.box, i ∈ t := by
    induction zs generalizing t with
    | nil => exact ⟨tape, by simp⟩
    | cons z zs ih =>
      obtain ⟨⟨_, lk, _, _, _⟩, tail⟩ := tape
      obtain ⟨rest, live⟩ := ih (t.erase z.box) tail
      refine ⟨rest, fun i m => ?_⟩
      rcases List.mem_cons.mp m with rfl | hit
      · exact Finmap.mem_of_lookup_eq_some lk
      · exact (Finmap.mem_erase.mp (live i hit)).2
  obtain ⟨stripEq, boxesLive⟩ := strip_boxes p.jobs g boxes
  exact ⟨g, split, stripEq, nodesLive, boxesLive⟩

/-- Hull sewing preserves the low route fields and the field-9 exit of each
shortcut whose row belongs to the new core's internal area. -/
theorem routes_through_hull {p : Plan} {y : Data} {v : TieBookWrapper.Data} {ps : List Point}
    {base h : Heap} {w : SpineBack.Window}
    (routes : w.routes h) (skeleton : Skeleton y p.hull v ps base)
    (shortcut : ∀ d l u r, w.dirty d = l ++ u :: r →
      ∀ j, Hull.Field h u.addr 7 (.ptr j) → j ∈ area y) :
    w.routes (p.hull.heap v ps h) := by
  have keep {i j a} (e8 : j ≠ 8) (e9 : j ≠ 9) (read : Hull.Field h i j a) :
      Hull.Field (p.hull.heap v ps h) i j a :=
    (read.sew (es := p.hull.edges v ps) (fun _ _ => ⟨.inr e9, .inr e8⟩)).keep (.inr e8)
  have keys : (p.hull.heap v ps h).keys = h.keys := by
    rw [Hull.Window.heap, updField_keys, Hull.domain]
  intro d l u r eq
  obtain ⟨ne, live, cache, hop⟩ := routes d l u r eq
  refine ⟨ne, Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr live),
    keep (by decide) (by decide) cache, ?_⟩
  have exit {j a} (hit : Hull.Field h u.addr 7 (.ptr j))
      (read : Hull.Field h j 9 a) : Hull.Field (p.hull.heap v ps h) j 9 a := by
    simpa only [Hull.Field, hullKeep skeleton (shortcut d l u r eq j hit)] using read
  generalize Wipe.first (w.limit d) r = stop at hop ⊢
  cases hop with
  | free plain step =>
    exact .free (keep (by decide) (by decide) plain)
      (keep (by decide) (by decide) step)
  | fresh hit empty step =>
    exact .fresh (keep (by decide) (by decide) hit) (exit hit empty)
      (keep (by decide) (by decide) step)
  | skip hit dest read =>
    exact .skip (keep (by decide) (by decide) hit) (exit hit dest)
      (keep (by decide) (by decide) read)

end DCH.Unified.Merger.PhysMergerFinal.CoreClosure
