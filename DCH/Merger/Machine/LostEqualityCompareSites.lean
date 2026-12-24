module

public import DCH.Merger.Machine.LostEqualityComparison

/-! Run the complete local occurrence difference directly on the two site
windows. Every scan cell, allocation, rational comparison and queue write
belongs to this execution, including accesses to shared surviving events. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open BridgeCode.CertificateDifference (Ordered addresses changed)
open scoped Classical

def startOldSites : Code := ops [.assignment (.copy 52 80),.assignment (.copy 55 81),.assignment (.copy 5 82)]
def startNewSites : Code := ops [.assignment (.copy 82 90),.assignment (.copy 82 36),.assignment (.copy 62 80),.assignment (.copy 63 81),.assignment (.copy 5 82)]
def finishSites : Code := .seq (assign (.copy 82 91)) (assign (.copy 82 38))
def compareSites : Routine R F := .seq 5 (startOldSites.code 5) (.seq 5 copySites
  (.seq 5 (startNewSites.code 5) (.seq 5 copySites (.seq 5 (finishSites.code 5) CertificateDifference.both))))

private theorem ComparisonRows.framed {h k : Storage} {xs} (old : ComparisonRows h xs)
    (keep : ∀i f,f≠4 → read k i f=read h i f) : ComparisonRows k xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨d,pos,n,den⟩,next,ref,⟨d',pos',n',den'⟩,rest⟩ := old
    exact ⟨⟨d,pos,(keep _ 0 (by decide)).trans n,(keep _ 7 (by decide)).trans den⟩,
      (keep _ 1 (by decide)).trans next,(keep _ 2 (by decide)).trans ref,⟨d',pos',(keep _ 0 (by decide)).trans n',(keep _ 7 (by decide)).trans den'⟩,ih rest⟩

structure ComparisonResult (s t : Mem) (old new_ : List ComparisonRow) : Prop where
  lost : t.reg 42=nextAt (addresses (changed (old.map ComparisonRow.key) (new_.map ComparisonRow.key))) .nil
  lostThread : Links t.heap 4 (addresses (changed (old.map ComparisonRow.key) (new_.map ComparisonRow.key))) .nil
  born : t.reg 20=nextAt (addresses (changed (new_.map ComparisonRow.key) (old.map ComparisonRow.key))) .nil
  bornThread : Links t.heap 4 (addresses (changed (new_.map ComparisonRow.key) (old.map ComparisonRow.key))) .nil
  oldRows : ComparisonRows t.heap old
  newRows : ComparisonRows t.heap new_
  kept : ∀i∈s.heap.keys,∀f,read t.heap i f=read s.heap i f
  size : t.size=s.size+old.length+new_.length
  scratch : ∀r∈old++new_,r.addr∉s.heap.keys
  sources : ∀r∈old++new_,r.publicId∈s.heap.keys
  oldHead : t.reg 90=comparisonHead old
  newHead : t.reg 91=comparisonHead new_
  unique : (old.map ComparisonRow.addr++new_.map ComparisonRow.addr).Nodup
  domain : t.heap.keys=s.heap.keys∪(old.map ComparisonRow.addr++new_.map ComparisonRow.addr).toFinset

theorem compare_sites (s : Mem) (P : Set ℕ) (ends : Point→EndRow)
    (old new_ : List SiteRow) (ks ls : List SiteKey) (stop end_ : Word)
    (src : Segment s.heap stop old) (mark : Marks s.heap P ends ks old)
    (dst : Segment s.heap end_ new_) (next : Marks s.heap P ends ls new_)
    (ord : ((ks.filterMap (eventValue ends)).map Prod.snd).Pairwise (·<·))
    (ord' : ((ls.filterMap (eventValue ends)).map Prod.snd).Pairwise (·<·))
    (cur : s.reg 52=headTo stop old) (stop_ : s.reg 55=stop)
    (cur' : s.reg 62=headTo end_ new_) (end' : s.reg 63=end_) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (xs ys : List ComparisonRow),compareSites.Runs s t (120*(old.length+new_.length)+55) (s.size+xs.length+ys.length) ∧
      xs.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse ∧
      ys.map ComparisonRow.source=(ls.filterMap (eventValue ends)).reverse ∧ ComparisonResult s t xs ys ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 ∧ t.reg 49=s.reg 49 := by
  let a := ((s.put 80 (s.reg 52)).put 81 (s.reg 55)).put 82 (s.reg 5)
  have boot : startOldSites.exec s=some a := rfl
  obtain ⟨u,xs,copy,xvalues,la,xc,_,top,_,kept⟩ := copy_sites a P ends old ks stop src mark cur stop_ nul nul zero
  let b := ((((u.put 90 (u.reg 82)).put 36 (u.reg 82)).put 80 (u.reg 62)).put 81 (u.reg 63)).put 82 (u.reg 5)
  have switch_ : startNewSites.exec u=some b := rfl
  have ni : b.reg 5=.nil := (kept 5 (by decide)).trans nul
  have ze : b.reg 19=.scalar 0 := (kept 19 (by decide)).trans zero
  obtain ⟨v,ys,copy',yvalues,lb,yc,ysStream,top',_,kept'⟩ := copy_sites b P ends new_ ls end_ (dst.allocated la) (Marks.allocated la next)
    ((kept 62 (by decide)).trans cur') ((kept 63 (by decide)).trans end') ni ni ze
  let w := (v.put 91 (v.reg 82)).put 38 (v.reg 82)
  have switch' : finishSites.exec v=some w := rfl
  have old_ : ComparisonRows w.heap xs := xc.allocated lb
  have newRows : ComparisonRows w.heap ys := yc
  have n : w.reg 5=.nil := (kept' 5 (by decide)).trans ni
  have z : w.reg 19=.scalar 0 := (kept' 19 (by decide)).trans ze
  obtain ⟨t,run,keys,hd,links,hd',links',frame,ni',ze',pv,su,untouched,regs⟩ := CertificateDifference.both_run w (xs.map ComparisonRow.key) (ys.map ComparisonRow.key)
    (comparison_order xs _ xvalues ord) (comparison_order ys _ yvalues ord') old_.stream ysStream
    (ComparisonRows.distinct xs la) (ComparisonRows.distinct ys lb) n z
    ((kept' 36 (by decide)).trans (top.trans (ComparisonRows.read_head xs))) (top'.trans (ComparisonRows.read_head ys))
  have one : u.size=s.size+xs.length := by change u.heap.keys.card=s.heap.keys.card+_;simpa only [List.length_map,a,Store.put] using la.size
  have two : v.size=u.size+ys.length := by change v.heap.keys.card=u.heap.keys.card+_;simpa only [List.length_map,b,Store.put] using lb.size
  have small (ks : List SiteKey) (vs : List SiteRow) (cs : List ComparisonRow) {h : Storage}
      (rows : Marks h P ends ks vs) (vals : cs.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse) :
      cs.length≤vs.length := by
    have count := congrArg List.length vals
    simp only [List.length_map,List.length_reverse] at count
    exact count ▸ (List.length_filterMap_le ..).trans_eq rows.length_eq
  have ox := small _ _ _ mark xvalues
  have oy := small _ _ _ next yvalues
  have total := Routine.seq_runs 5 (startOldSites.sound 5 boot).1 (Routine.seq_runs 5 copy
    (Routine.seq_runs 5 (startNewSites.sound 5 switch_).1 (Routine.seq_runs 5 copy' (Routine.seq_runs 5 (finishSites.sound 5 switch').1 run))))
  have off (cs : List ComparisonRow) {h k} (al : Allocated h k (cs.map ComparisonRow.addr)) (i : ℕ) (mem : i∈h.keys) :
      i∉addresses (cs.map ComparisonRow.key) := by
    simpa [addresses,List.map_map,Function.comp_def,ComparisonRow.key] using (fun found => separate_nodes al i found mem : i∉cs.map ComparisonRow.addr)
  have keep (i : ℕ) (mem : i∈s.heap.keys) (f : Fin F) : read t.heap i f=read s.heap i f := by
    have lu : i∈u.heap.keys := base_live la mem
    rw [untouched i f (off xs la i mem) (off ys lb i lu)]
    change read v.heap i f=read s.heap i f
    obtain ⟨rec,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    have held : u.heap.lookup i=some rec := la.lookup lk
    have kept_ : v.heap.lookup i=some rec := lb.lookup held
    simp [FingerTree.Code.read,lk,kept_]
  refine ⟨t,xs,ys,total.mono ?_ ?_,xvalues,yvalues,
    ⟨hd,links,hd',links',old_.framed frame,newRows.framed frame,keep,?_,?_,?_,
      (regs 90 (by decide)).trans ((kept' 90 (by decide)).trans top),(regs 91 (by decide)).trans top',?_,?_⟩,
    pv.trans ((kept' 0 (by decide)).trans (kept 0 (by decide))),su.trans ((kept' 3 (by decide)).trans (kept 3 (by decide))),
    ni'.trans n,ze'.trans z,(regs 49 (by decide)).trans ((kept' 49 (by decide)).trans (kept 49 (by decide)))⟩
  · change 6+1+(30*old.length+4+1+(10+1+(30*new_.length+4+1+(3+1+(90*((xs.map ComparisonRow.key).length+(ys.map ComparisonRow.key).length)+23)))))≤_
    simp only [List.length_map];omega
  · change max s.size (max (s.size+xs.length) (max u.size (max (u.size+ys.length) (max v.size v.size))))≤_
    rw [two,one];omega
  · change t.heap.keys.card=_
    rw [keys]
    change v.size=_
    omega
  · intro r m orig
    rcases List.mem_append.mp m with x|y
    · exact separate_nodes la _ (List.mem_map_of_mem (f:=ComparisonRow.addr) x) orig
    · exact separate_nodes lb _ (List.mem_map_of_mem (f:=ComparisonRow.addr) y) (base_live la orig)
  · intro r m
    rcases List.mem_append.mp m with x|y
    · exact Retained.read_live (mark.copied xvalues r x).2.1.choose_spec.2.1
    · exact Retained.read_live (next.copied yvalues r y).2.1.choose_spec.2.1

  · exact List.nodup_append.mpr ⟨la.nodup,lb.nodup,fun x hx y hy e => separate_nodes lb y hy (e ▸ la.listed x hx)⟩
  · have domain {h k : Storage} {is_} (a : Allocated h k is_) : k.keys=h.keys∪is_.toFinset := by
      induction a with
      | nil => simp
      | push _ i r _ ih => rw [insertKeys,ih];simp
    rw [keys]
    change v.heap.keys=_
    have old := domain la
    change u.heap.keys=s.heap.keys∪_ at old
    have new_ := domain lb
    change v.heap.keys=u.heap.keys∪_ at new_
    rw [new_,old,List.toFinset_append,Finset.union_assoc]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
