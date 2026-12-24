module

public import DCH.Merger.Machine.ClippedStitchCopies
import Mathlib.Tactic

/-! A strict scan of the sentinel and roof samples leaves the true old
sentinels in registers. The geometric stitch theorem identifies the exact
new interior chain by deleting those two optional samples. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts
open scoped Classical

theorem WingPorts.copy {s t : Mem} {left right loc} (old : WingPorts s left right loc)
    (frame : Grows s.heap t.heap) (l : t.reg 147=s.reg 147) (r : t.reg 148=s.reg 148) : WingPorts t left right loc := by
  obtain ⟨x,out⟩ := old.leftForward
  obtain ⟨y,inc⟩ := old.rightBackward
  exact ⟨l.trans old.leftHead,r.trans old.rightHead,frame.links old.leftLinks,frame.links old.rightLinks,⟨x,frame.links out⟩,⟨y,frame.links inc⟩,
    fun p m => frame.sample (old.coordinates p m),old.unique⟩

def stitchScan : Routine R F := .seq 5 copyStitch HullScan.run
def stitchWork (n : ℕ) := copyWork n+1+HullScan.start.cost+1+(HullScan.scanOverhead+2*HullScan.pushUnit)*(n+2)+1

structure Trimmed (result : List HullScan.Row) (l c r : List Point) where
  leftClone : Option HullScan.Row
  middle : List HullScan.Row
  rightClone : Option HullScan.Row
  split : result=leftClone.toList++middle++rightClone.toList
  leftPoint : leftClone.map Prod.snd=l.head?
  core : middle.map Prod.snd=c
  rightPoint : rightClone.map Prod.snd=r.head?

private theorem lift_head {q : Option Point} {xs : List HullScan.Row} (eq : xs.map Prod.snd=q.toList) :
    ∃o : Option HullScan.Row,o.toList=xs ∧ o.map Prod.snd=q := by
  cases q with
  | none => exact ⟨none,(List.map_eq_nil_iff.mp eq).symm,rfl⟩
  | some p =>
    obtain ⟨x,hx,e⟩ := List.map_eq_singleton_iff.mp eq
    exact ⟨some x,hx.symm,congrArg some e⟩

theorem trim_rows (xs : List HullScan.Row) (l c r : List Point)
    (values : xs.map Prod.snd=l.head?.toList++c++r.head?.toList) : Nonempty (Trimmed xs l c r) := by
  obtain ⟨ls,rs,shape,begin_,last⟩ := List.map_eq_append_iff.mp values
  obtain ⟨hs,middle,slab,before,core⟩ := List.map_eq_append_iff.mp begin_
  obtain ⟨lf,lrows,lp⟩ := lift_head before
  obtain ⟨rt,rrows,rp⟩ := lift_head last
  exact ⟨⟨lf,middle,rt,by rw [lrows,rrows,shape,slab],lp,core,rp⟩⟩

structure ScannedStitch (s : Mem) (base : Finset ℕ) (merged : List Point) where
  inputs : List HullScan.Row
  result : List HullScan.Row
  inputPort : s.reg 149=sampleHead inputs
  outputPort : s.reg 161=sampleHead result
  inputList : SampleRows s.heap inputs
  outputList : HullScan.HullRows s.heap result
  outputValue : result.map Prod.snd=merged
  ordered : result.Sublist inputs.reverse
  unique : (inputs.map Prod.fst).Nodup
  separate : ∀i∈inputs.map Prod.fst,i∉base

theorem stitch_scan (s : Mem) {base raw core l r} (loc : Point→ℕ) (wings : WingPorts s l r loc) (roof : LocalRoof s raw core base)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let pts := l.head?.toList++core++r.head?.toList
    let merged := (Scan.build pts).1
    ∃t,stitchScan.Runs s t (stitchWork core.length) (s.size+pts.length) ∧ t.size=s.size+pts.length ∧
      Grows s.heap t.heap ∧ WingPorts t l r loc ∧ (∃out : ScannedStitch t s.heap.keys merged,out.inputs.length=pts.length) ∧
      t.reg 144=sampleHead roof.samples ∧ ∀j : Reg,j.val<143 → t.reg j=s.reg j := by
  obtain ⟨a,materialize,szA,⟨buf⟩,grow,oldSamples,ports⟩ := copy_stitch s loc wings roof nil_ zero
  obtain ⟨t,rows,scan,frame,top,chain,geom,sub,rawHead,regs⟩ := HullScan.scan_stack a buf
    ((ports _ (.inl (by decide))).trans nil_) ((ports _ (.inl (by decide))).trans zero)
  have tSize : t.size=a.size := congrArg Finset.card frame.1
  have growth : Grows s.heap t.heap := by
    refine ⟨fun _ live => frame.1 ▸ grow.1 live,?_⟩
    intro i live f
    exact (frame.2 _ _ (.inl fun hit => buf.private_ i hit live)).trans (grow.2 i live f)
  have length : (l.head?.toList++core++r.head?.toList).length≤core.length+2 := by
    cases l <;> cases r <;> simp
  have cost := Nat.mul_le_mul_left (HullScan.scanOverhead+2*HullScan.pushUnit) length
  refine ⟨t,(Routine.seq_runs 5 materialize scan).mono (by dsimp only [stitchWork];omega) (by omega),by omega,growth,
    wings.copy growth ((regs _ (by decide)).trans (ports _ (.inr (.inl rfl)))) ((regs _ (by decide)).trans (ports _ (.inr (.inr rfl)))),
    ⟨⟨buf.rows,rows,rawHead,top,frame.copyPending buf.stored,chain,geom,sub,buf.distinct,buf.private_⟩,by simpa only [List.length_map,List.length_reverse] using congrArg List.length buf.values⟩,
    (regs 144 (by decide)).trans oldSamples,fun j low => (regs j (by omega)).trans (ports j (.inl low))⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
