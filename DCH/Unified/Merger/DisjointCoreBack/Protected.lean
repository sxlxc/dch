module
public import DCH.Unified.Merger.DisjointCoreBack.Frame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow Queue DisjointCoreFront

/-- A protected shortcut keeps its locator mark through the slab splice. -/
theorem Slab.Result.surviving_mark {p : Slab.Plan} {j : Fin 10} {v : Loc} {r : Row}
    {h f g : Heap} {cut : ℕ} (ready : Slab.Ready p h f) (out : Slab.Result p j f g)
    (mv : v ∈ p.vs) (rd : f.lookup v.addr = some r) (mark : r 7 = .ptr cut)
    (survives : cut ∉ p.old) (pre : p.hook.pre ≠ some v.addr)
    (post : p.hook.post ≠ some v.addr) (root : p.hook.root ≠ v.addr) :
    ∃ q, g.lookup v.addr = some q ∧ q 7 = .ptr cut := by
  have unpainted : ∀ cs ws, cs.map Cut.symbolic = p.w.result.2 →
      DisjointCoreCreate.Mark.Trace false p.vs cs ws → v.addr ∉ DisjointCoreCreate.Mark.keys ws := by
    rcases ready.marks v mv r rd with nil | ⟨i,ptr,old | ⟨_,away⟩⟩
    · rw [mark] at nil
      contradiction
    · exact (survives (Word.ptr.inj (ptr.symm.trans mark) ▸ old)).elim
    exact away
  obtain ⟨base,pub,rfl⟩ := out.output
  have keep := (pub.lookup_of_unpainted (Finmap.mem_of_lookup_eq_some rd) pre post root unpainted).trans
    (Slab.clear_preserving rd (show ¬ Slab.retiredMark p.old (r 7) by rw [mark]; exact survives))
  by_cases last : p.stop = some v.addr
  · rw [last]
    exact ⟨_,updField_lookup_self _ _ keep,(Function.update_of_ne (by decide : (7 : Fin 10) ≠ 1) ..).trans mark⟩
  exact ⟨r,(updField_lookup_ne _ _ last).trans keep,mark⟩

def Protected (p : Plan) (i : ℕ) := (∃ b, i ∈ nodes p.x b) ∨ i ∈ p.jobs.map Job.box

structure Isolation (p : Plan) : Prop where
  slabs : ∀ qs rs h f u b, Bridged p qs rs h → CutInput p.left p.right h f →
    Slab.Result p.left 6 f u → Slab.Ready p.right u b →
    ∀ i, Protected p i → Slab.Untouched p.left f i ∧ Slab.Untouched p.right b i
  sites : ∀ qs rs g l r, WithCuts p qs rs g → Segment.Ready l g → Segment.Ready r (l.result 4 g) →
    siteArgs l r = siteArgs p.west p.east → l.fresh.length+r.fresh.length = p.count →
    ∀ i, Protected p i → l.Outside i ∧ r.Outside i

variable {p : Plan} {qs : List Ticket} {rs : List SearchResult} {H h f g : Heap}

theorem Joined.protectedRows (a : Joined p qs rs H) (n : Isolation p) :
    ∃ h, Bridged p qs rs h ∧ ∀ i, Protected p i → H.lookup i = h.lookup i := by
  obtain ⟨g,l,r,cut,lp,rp,eq,c,rfl⟩ := a.rows
  obtain ⟨h,f,br,entry,⟨u,b,left,mid,right⟩⟩ := cut.rows
  refine ⟨_,br,?_⟩
  intro i m
  obtain ⟨xl,xr⟩ := n.slabs _ _ _ _ _ _ br entry left mid _ m
  obtain ⟨sl,sr⟩ := n.sites _ _ _ _ _ cut lp rp eq c _ m
  exact (sr.keep _ 5).trans ((sl.keep _ 4).trans
    ((xr.preserve mid right).trans (xl.preserve entry.left left)))

def strip (g : Heap) (zs : List Job) := zs.foldl (fun k z => k.erase z.box) g

theorem pendingBoxes {x : Data} {zs : List Job} (a : Pending x h zs)
    (same : ∀ i ∈ zs.map Job.box, Away x i → i ∈ h → g.lookup i = h.lookup i)
    (nd : (zs.map Job.box).Nodup) : Hull.Boxes (strip g zs) g zs := by
  induction zs generalizing g with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨p,tail⟩ := a
    obtain ⟨r,rd,l,u,_,_,_,k⟩ := p.inbox
    obtain ⟨off,n⟩ := List.nodup_cons.mp nd
    refine ⟨⟨_,(same _ List.mem_cons_self p.external
      (Finmap.mem_of_lookup_eq_some rd)).trans rd,l,u,k⟩,ih tail ?_ n⟩
    intro i m v w
    exact (Finmap.lookup_erase_ne (show i ≠ z.box from fun e => off (e ▸ m))).trans
      (same _ (.tail _ m) v w)

structure Partition (p : Plan) (H h f : Heap) : Prop where
  split : ∃ g, Split H h g ∧ strip g p.jobs = f ∧
    (∀ b, ∀ i ∈ nodes p.x b, i ∈ h) ∧ (∀ i ∈ p.jobs.map Job.box, i ∈ g)

theorem Stages.boxes (a : Stages p) : (p.jobs.map Job.box).Nodup := by
  have eq {zs xs} (w : Assignments p.x p.frame zs xs) : zs.map Job.box = dividers xs := by
    induction zs generalizing xs with
    | nil => cases xs <;> first | contradiction | rfl
    | cons z zs ih =>
      cases xs with
      | nil => contradiction
      | cons e es => exact congrArg₂ List.cons w.1.box (ih w.2)
  rw [eq a.wire.assignments]
  exact a.queue.distinct

theorem Partition.read (sp : Partition p H h f) (a : Joined p qs rs H) (n : Isolation p)
    (stages : Stages p) :
    Tracks p.x (installed p.jumps p.jobs) h ∧ ∃ g, Split H h g ∧ Hull.Boxes f g p.jobs := by
  have wire := stages.wire
  obtain ⟨g,part,rfl,live,tape⟩ := sp.split
  obtain ⟨u,br,eq⟩ := a.protectedRows n
  obtain ⟨k,ids,drain,bind,tracks,tab,rows,write⟩ := br.rows
  obtain ⟨_,slots,boxes,done⟩ := drain.rows
  have pending := (bind.pending done (List.Subset.refl _) (by rw [slots,boxes];exact wire.apart)).1
  refine ⟨tracks.move ?_,g,part,pendingBoxes pending ?_ stages.boxes⟩
  · intro b i m
    have mem := live _ _ m
    exact (Finmap.lookup_union_left mem).symm.trans
      (part.eq ▸ eq i (.inl ⟨b,m⟩))
  intro i m off old
  have free : i ∉ h := fun hit => part.sep _ hit (tape _ m)
  have e := eq i (.inr m)
  rw [part.eq,Finmap.lookup_union_right free] at e
  apply e.trans (write.same _ off old (wire.boxes m) ?_)
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact (rows.jobs z mz).2.1

end DCH.Unified.Merger.DisjointCoreBack
