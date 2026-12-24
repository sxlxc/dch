module

public import DCH.Merger.Machine.LostEqualityReclaim

/-! All scratch rows in the local equality difference are released before
return. The two public output queues can be consumed on the same heap as
the represented source and certificate directories. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open scoped Classical

def localDelta : Routine R F := .seq 5 compareSites (.seq 5 projectQueues reclaimOccurrences)

structure LocalDelta (s t : Mem) (xs ys lost born : List ComparisonRow) : Prop where
  retired : SelectedRows xs ys lost
  issued : SelectedRows ys xs born
  lostHead : t.reg 42=nextAt (publicIds lost) .nil
  lostLinks : Links t.heap 4 (publicIds lost) .nil
  bornHead : t.reg 20=nextAt (publicIds born) .nil
  bornLinks : Links t.heap 4 (publicIds born) .nil
  bornStream : CertificateDifference.Stream t.heap (born.map ComparisonRow.source)
  keys : t.heap.keys=s.heap.keys
  frame : ∀i f,i∉publicIds lost++publicIds born ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f
  refs : RefsKept s.heap t.heap
  previous : t.reg 0=s.reg 0
  following : t.reg 3=s.reg 3
  nil_ : t.reg 5=.nil
  zero : t.reg 19=.scalar 0
  pivot : t.reg 49=s.reg 49

theorem local_delta (s : Mem) (P : Set ℕ) (ends : Point→EndRow)
    (old new_ : List SiteRow) (ks ls : List SiteKey) (stop end_ : Word)
    (src : Segment s.heap stop old) (mark : Marks s.heap P ends ks old)
    (dst : Segment s.heap end_ new_) (next : Marks s.heap P ends ls new_)
    (ord : ((ks.filterMap (eventValue ends)).map Prod.snd).Pairwise (·<·))
    (ord' : ((ls.filterMap (eventValue ends)).map Prod.snd).Pairwise (·<·))
    (cur : s.reg 52=headTo stop old) (stop_ : s.reg 55=stop)
    (cur' : s.reg 62=headTo end_ new_) (end' : s.reg 63=end_) (nul : s.reg 5=.nil) (ze : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (xs ys lost born : List ComparisonRow),localDelta.Runs s t (139*(old.length+new_.length)+91) (s.size+xs.length+ys.length) ∧
      xs.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse ∧
      ys.map ComparisonRow.source=(ls.filterMap (eventValue ends)).reverse ∧ LocalDelta s t xs ys lost born := by
  obtain ⟨u,xs,ys,cmp,xval,yval,comp,pre,post,ni,zero,pivot⟩ := compare_sites s P ends old new_ ks ls stop end_ src mark dst next
    ord ord' cur stop_ cur' end' nul ze
  obtain ⟨v,as_,bs,walk,retired,issued,out⟩ := project_queues comp (comparison_order xs _ xval ord) (comparison_order ys _ yval ord') ni zero
  let ids := scratchIds xs++scratchIds ys
  have original (i) (m : i∈publicIds as_++publicIds bs) : i∈s.heap.keys := by
    rcases List.mem_append.mp m with m|m
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact comp.sources p (List.mem_append_left _ (retired.subset _ h))
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact comp.sources p (List.mem_append_right _ (issued.subset _ h))
  have scratch (i) (m : i∈ids) : i∉s.heap.keys := by
    rcases List.mem_append.mp m with m|m
    · obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
      exact comp.scratch _ (List.mem_append_left _ h)
    · obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
      exact comp.scratch _ (List.mem_append_right _ h)
  have off {i} (m : i∈ids) : i∉publicIds as_++publicIds bs := fun hit => scratch i m (original i hit)
  have hd (rows : List ComparisonRow) : comparisonHead rows=nextAt (scratchIds rows) .nil := by cases rows <;> rfl
  obtain ⟨t,free,heap,keep,regs⟩ := reclaim_occurrences v (scratchIds xs) (scratchIds ys)
    ((out.regs 90 (by decide)).trans (comp.oldHead.trans (hd xs))) ((out.regs 91 (by decide)).trans (comp.newHead.trans (hd ys)))
    (comp.oldRows.thread.copy (fun i m => out.frame i 1 (.inl (off (List.mem_append_left _ m)))))
    (comp.newRows.thread.copy (fun i m => out.frame i 1 (.inl (off (List.mem_append_right _ m))))) comp.unique
  have domain : t.heap.keys=s.heap.keys := by
    rw [heap,Arena.clearedRows_keys,out.keys,comp.domain]
    ext i
    change i∈(s.heap.keys∪ids.toFinset)\ids.toFinset ↔ _
    simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
    exact ⟨fun h => h.1.resolve_right h.2,fun old => ⟨.inl old,fun m => scratch i m old⟩⟩
  have public_ (i) (m : i∈publicIds as_++publicIds bs) (f : Fin F) := keep i f (fun hit => off hit m)
  have held (i) (f : Fin F) (h : i∉publicIds as_++publicIds bs ∨ (f≠1 ∧ f≠4)) : read t.heap i f=read s.heap i f := by
    by_cases mem : i∈s.heap.keys
    · exact (keep i f (fun m => scratch i m mem)).trans ((out.frame i f h).trans (comp.kept i mem f))
    · have absent : i∉t.heap.keys := domain.symm ▸ mem
      simp [FingerTree.Code.read,Finmap.lookup_eq_none.mpr mem,Finmap.lookup_eq_none.mpr absent]
  have stream {ds : List ComparisonRow} (part : CertificateDifference.Stream v.heap (ds.map ComparisonRow.source))
      (live : ∀r∈ds,r.publicId∈publicIds as_++publicIds bs) : CertificateDifference.Stream t.heap (ds.map ComparisonRow.source) := by
    induction ds with
    | nil => trivial
    | cons x xs ih =>
      obtain ⟨⟨d,pos,num,den⟩,link,rest⟩ := part
      have key := live x List.mem_cons_self
      exact ⟨⟨d,pos,(public_ _ key 0).trans num,(public_ _ key 7).trans den⟩,(public_ _ key 1).trans link,ih rest (fun r m => live _ (.tail _ m))⟩
  have between : RefsKept s.heap t.heap := by
    intro i prior
    by_cases hit : i∈publicIds as_++publicIds bs
    · have same := public_ i hit 1
      rcases List.mem_append.mp hit with left|right
      · exact (links_ref out.lostNext left).copy same
      · exact (links_ref out.bornNext right).copy same
    · exact prior.copy (held i 1 (.inl hit))
  have all_ := Routine.seq_runs 5 cmp (Routine.seq_runs 5 walk free)
  have small (ks : List SiteKey) (vs : List SiteRow) (cs : List ComparisonRow) {h : Storage}
      (rows : Marks h P ends ks vs) (vals : cs.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse) : cs.length≤vs.length := by
    have count := congrArg List.length vals
    simp only [List.length_map,List.length_reverse] at count
    exact count ▸ (List.length_filterMap_le ..).trans_eq rows.length_eq
  have a := small _ _ _ mark xval
  have b := small _ _ _ next yval
  have c := retired.sub.length_le
  have d := issued.sub.length_le
  simp only [List.length_reverse] at c d
  have vs : v.size=u.size := congrArg Finset.card out.keys
  refine ⟨t,xs,ys,as_,bs,all_.mono ?_ ?_,xval,yval,⟨retired,issued,(regs 42 (by decide)).trans out.lostHead,
    out.lostLinks.copy (fun i m => public_ _ (List.mem_append_left _ m) 4),(regs 20 (by decide)).trans out.bornHead,
    out.bornLinks.copy (fun i m => public_ _ (List.mem_append_right _ m) 4),
    stream out.bornStream (fun r m => List.mem_append_right _ (List.mem_map_of_mem (f:=ComparisonRow.publicId) m)),domain,held,between,
    (regs 0 (by decide)).trans ((out.regs 0 (by decide)).trans pre),(regs 3 (by decide)).trans ((out.regs 3 (by decide)).trans post),
    (regs 5 (by decide)).trans ((out.regs 5 (by decide)).trans ni),(regs 19 (by decide)).trans ((out.regs 19 (by decide)).trans zero),
    (regs 49 (by decide)).trans ((out.regs 49 (by decide)).trans pivot)⟩⟩
  · simp only [scratchIds,List.length_map];omega
  · rw [vs,comp.size];simp

end DCH.Merger.Physical.PaperReplace.EqualityIndex
