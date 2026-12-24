module

public import DCH.Merger.Machine.LostEqualityRepair

/-! A native cache refresh clears the retired band, switches to the new band,
and installs its facing equalities. The geometric archives can belong to
different epochs. Shared physical wings keep their cache contents. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality Historical Set GuardIndex Overlay
open scoped Classical

theorem patch_other {S V G} {table : CandidateTable S} {a b : SiteEnd S V G} {ss : Sites table a b}
    {row : EdgeEquality S V G→EndRow} {xs} (img : SiteImage row ss xs) (cols : ∀e,(row e).column=e.point.1)
    (h : Storage) (room : Point→ℕ) (side retire : Bool) (i : ℕ) (d : Bool) :
    read (patch room side retire xs h) i (field (!side) d)=read h i (field (!side) d) := by
  rw [img.project cols]
  apply edit_frame
  intro v m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact .inr (by change field (!side) d ≠ field side u.right; cases side <;> cases d <;> cases u.right <;> decide)

def switchWindow : Code := .seq (assign (.copy 62 52)) (assign (.copy 63 55))
def refresh (side : Bool) : Routine R F :=
  .seq 5 (windowSweep side true) (.seq 5 (switchWindow.code 5) (windowSweep side false))

variable {S V T U : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {tab : CandidateTable U}
  {row : EdgeEquality S V G→EndRow} {next : EdgeEquality U T K→EndRow}
  {a b p q : SiteEnd S V G} {a' b' p' q' : SiteEnd U T K}
  {ss : Sites table a b} {ss' : Sites tab a' b'} {part : ss.Local p q} {part' : ss'.Local p' q'}
  {s : Mem} {P : Set ℕ} {loc loc' room : Point→ℕ} {D : Set Point} {side : Bool}

theorem refresh_run (old : Window row part s.heap P loc room) (new_ : Window next part' s.heap P loc' room)
    (same : old.before=new_.before ∧ old.after_=new_.after_)
    (cols : ∀e,(row e).column=e.point.1) (faces : ∀e,Facing e (row e).pair)
    (cols' : ∀e,(next e).column=e.point.1) (faces' : ∀e,Facing e (next e).pair)
    (live : ∀p∈D,room p∈s.heap.keys) (unique : ∀x∈V∪T,∀y∈D,room x=room y → x=y)
    (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P) (newPub : ∀q,loc' q∉P)
    (cache : Cache s.heap D room side (logOf row ss))
    (cur : s.reg 52=headTo (rowHead old.after_) old.middle) (end_ : s.reg 55=rowHead old.after_)
    (cur' : s.reg 62=headTo (rowHead new_.after_) new_.middle) (end' : s.reg 63=rowHead new_.after_)
    (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) :
    ∃t,(refresh side).Runs s t (63*(part.live.records.length+part'.live.records.length)+13) s.size ∧
      Cache t.heap D room side (logOf next ss') ∧ Frame P s.heap t.heap ∧
      (∀i d,read t.heap i (field (!side) d)=read s.heap i (field (!side) d)) ∧
      ∀i,preserved i → i≠55 → t.reg i=s.reg i := by
  obtain ⟨u,drop_,fr,held,oldHeap,regs⟩ := old.update_run true cols faces live
    (fun x mx => unique x (Finset.mem_union_left _ mx)) private_ public_ cache cur nil_ zero end_
  let k := (u.put 52 (u.reg 62)).put 55 (u.reg 63)
  have move : switchWindow.exec u=some k := rfl
  obtain ⟨w,wb,wm,wa⟩ := new_.framed (k:=k.heap) fr newPub
  have hcache : Cache k.heap D room side w.outside := by
    change Cache u.heap D room side w.outside
    simpa only [Window.outside,wb,wa,←same.1,←same.2] using (show Cache u.heap D room side old.outside from held)
  have keep (i : Reg) (safe_ : preserved i) (other : i≠55) : k.reg i=s.reg i :=
    (show k.reg i=u.reg i by simp [k,Store.put,other,safe_.2.1]).trans (regs i safe_)
  have start : k.reg 52=headTo (rowHead w.after_) w.middle := by
    rw [wa,wm];exact (regs 62 (by unfold preserved safe;decide)).trans cur'
  have stop : k.reg 55=rowHead w.after_ := by rw [wa];exact (regs 63 (by unfold preserved safe;decide)).trans end'
  obtain ⟨t,put_,frame,out,heap,keep_⟩ := w.update_run false cols' faces' (fun z m => fr.keys ▸ live z m)
    (fun x mx => unique x (Finset.mem_union_right _ mx)) private_ newPub hcache start
    ((keep 44 (by unfold preserved safe;decide) (by decide)).trans nil_)
    ((keep 54 (by unfold preserved safe;decide) (by decide)).trans zero) stop
  have run := Routine.seq_runs 5 drop_ (Routine.seq_runs 5 (switchWindow.sound 5 move).1 put_)
  have sz : u.size=s.size := congrArg Finset.card fr.keys
  refine ⟨t,run.mono (by change 63*_+4+1+(3+1+(63*_+4))≤_;omega)
    (by change max s.size (max u.size u.size)≤s.size;rw [sz];simp),out,fr.then_ frame,?_,fun i hi h55 => (keep_ i hi).trans (keep i hi h55)⟩
  intro i d
  rw [heap,patch_other w.changed cols']
  exact oldHeap ▸ patch_other old.changed cols s.heap room side true i d

end DCH.Merger.Physical.PaperReplace.EqualityIndex
