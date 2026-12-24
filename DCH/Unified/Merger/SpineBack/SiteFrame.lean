module
public import DCH.Unified.Merger.SpineBack.WipeHull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack GuardWindow GuardWindowBridge Schedule Queue DisjointCoreFront
variable {p : Plan} {l r : Segment} {i : ℕ} {g h f H : Heap} {ls : List ℕ}
  {qs : List Ticket} {rs : List SearchResult}

def Separate (l : Segment) (i : ℕ) :=
  (∀ a, (i,a) ∉ Anchor.batch l.fresh) ∧ ∀ u ∈ l.updates, u.row ≠ i

/-- A plain site may be a segment endpoint. Exclude it only from the cache
and incident-table writes, leaving its archive links free to change. -/
theorem segmentField {j k : Fin 10} {b : Word} (clean : Separate l i)
    (low : k.val < 6) (high : 7 ≤ j.val) (a : Hull.Field h i j b) :
    Hull.Field (l.result k h) i j b := by
  have save {u : Heap} {f : Fin 10} {w : Word} {o : Option ℕ}
      (small : f.val < 6) (src : Hull.Field u i j b) : Hull.Field (updField u o f w) i j b := by
    cases o with
    | none => exact src
    | some n => exact src.keep (.inr (by omega))
  unfold Segment.result DisjointCoreBack.Ends.patch
  apply save low
  iterate 4 apply save (by decide)
  rw [Hull.Field,Anchor.away clean.1,Reindex.away clean.2]
  exact a

structure SiteFrame (p : Plan) (ls : List ℕ) : Prop where
  queue : ∀ i ∈ ls, i ∉ p.events.map Event.slot ∧ i ∉ dividers p.events ∧
    Away p.x i ∧ i ∉ sites p.jobs
  table : ∀ qs rs g tab, Rerouted p.events p.frame g qs rs → JobTable p.x g tab p.jobs →
    ∀ i ∈ ls, OutsideTable p.x tab i
  slabs : ∀ qs rs h f u b, Bridged p qs rs h → CutInput p.left p.right h f →
    Slab.Result p.left 6 f u → Slab.Ready p.right u b →
    ∀ i ∈ ls, Slab.Untouched p.left f i ∧ Slab.Untouched p.right b i
  segments : ∀ qs rs g l r, WithCuts p qs rs g → Segment.Ready l g →
    Segment.Ready r (l.result 4 g) → siteArgs l r = siteArgs p.west p.east →
    l.fresh.length+r.fresh.length = p.count → ∀ i ∈ ls, Separate l i ∧ Separate r i

theorem SiteFrame.fields (safe : SiteFrame p ls) (a : Joined p qs rs H)
    (n : i ∈ ls) {row : Row} (lk : p.frame.lookup i = some row)
    {j : Fin 10} (high : 7 ≤ j.val) : Hull.Field H i j (row j) := by
  obtain ⟨g,l,r,cut,lp,rp,eq,c,rfl⟩ := a.rows
  obtain ⟨h,f,br,entry,⟨u,b,left,mid,right⟩⟩ := cut.rows
  obtain ⟨k,_,drain,_,_,tab,job,ins⟩ := br.rows
  obtain ⟨off,box,away,site⟩ := safe.queue _ n
  have rd := (drain.keep _ off box).trans lk
  have next_ := (ins.same _ away (Finmap.mem_of_lookup_eq_some rd) site
    (safe.table _ _ _ _ drain job _ n)).trans rd
  obtain ⟨xl,xr⟩ := safe.slabs _ _ _ _ _ _ br entry left mid _ n
  obtain ⟨sl,sr⟩ := safe.segments _ _ _ _ _ cut lp rp eq c _ n
  apply segmentField sr (by decide) high
  apply segmentField sl (by decide) high
  exact ⟨_,(xr.preserve mid right).trans ((xl.preserve entry.left left).trans next_),rfl⟩

theorem SiteFrame.ports (safe : SiteFrame p ls) (a : Joined p qs rs H)
    (part : Partition p H h f) (live : ∀ i ∈ ls, i ∈ h) : Ports p.frame h ls := by
  obtain ⟨_,s,_⟩ := part.split
  intro i m row lk
  obtain ⟨b,rd,l⟩ := safe.fields a m lk (j:=7) (by decide)
  obtain ⟨q,at_,r⟩ := safe.fields a m lk (j:=8) (by decide)
  obtain rfl := Option.some.inj (at_.symm.trans rd)
  rw [s.eq,Finmap.lookup_union_left (live _ m)] at rd
  exact ⟨_,rd,l,r⟩

end DCH.Unified.Merger.SpineBack
