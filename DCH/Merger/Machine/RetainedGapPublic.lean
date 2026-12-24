module

public import DCH.Merger.Machine.RetainedGapPacket

/-! Public retained Replace, after any dispatch that preserves the
physical singleton input and its two argument registers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode
open scoped Classical

theorem retain_after_guard (P : Routine R F) (s : (interface P).machine.State) {I A B loc room} (img : Image s.heap I A B loc room)
    (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L) (keeps : p∈L) (ex : exclusive I)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i) (m : Mem) :
    let pack := (interface P).marshalUsing s reuse L
    let J := I.replace d p L
    m.heap=pack.state.heap → m.reg 0=.ptr (loc p) → m.reg 1=pack.head →
    ∃ (t : Mem) (A' B' : List Cell),(retain d).Runs m t 39 m.size ∧ t.reg 2=.nil ∧
      Image t.heap J A' B' loc room ∧ (basesOf A B).update (basesOf A' B') I d p pack.bases ∧
      (∀q∈I.visible,∀i,read s.heap (loc q) 0=some (.ptr i) → (basesOf A' B').owns J q i → read t.heap (loc q) 0=some (.ptr i)) ∧
      I.report J=[] ∧ t.size=s.heap.keys.card ∧ m.size≤s.heap.keys.card+2 := by
  dsimp only;intro heap port arg
  obtain ⟨_,_,_,_,_,ready,_⟩ := img.public_.table
  obtain rfl := Solo.retain_one ready.legal legal keeps
  obtain ⟨old,mem,x,pt,xp,bs,hd,ext,pay,fresh_,base,size⟩ := retained_packet P s img legal.present ex reuse (policy p List.mem_cons_self)
  obtain ⟨t,run,nil_,out,bases,preserve,freed⟩ := retain_run m img mem ex (heap ▸ ext) fresh_ (heap ▸ pay) (xp.trans pt.symm) base (pt ▸ port) (arg.trans hd)
  have cap : m.size=s.heap.keys.card+(if old.base=x.base then 1 else 2) := (congrArg (fun h : Storage => h.keys.card) heap).trans size
  rw [Retained.unchanged]
  refine ⟨t,_,_,run,nil_,out,?_,preserve,Retained.no_report I,by omega,?_⟩
  · rw [bs,←pt];exact bases
  · split at cap <;> omega

end DCH.Merger.Physical.PaperReplace.GapCreate
