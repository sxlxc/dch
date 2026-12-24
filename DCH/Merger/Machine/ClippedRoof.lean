module

public import DCH.Merger.Machine.ClippedWindowBuffer
public import DCH.Merger.Machine.ClippedScanWindow
import Mathlib.Tactic

/-! The complete local array in Apply Shortcuts: a single machine
execution from the publicly spliced heap to the canonical clipped roof.
The generated sample list and both ends of the numerical scan remain
addressable, and all represented source rows are framed by the scan. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def stageRoof (d : Bool) : Routine R F := .seq 5 (stageBuffer d) HullScan.run

def bufferWork (d : Bool) (n : ℕ) :=
  (49+perMark d+perProjection d)*n+(readAnchors d).cost+Capture.purge.cost+41+1+
    (bootWindow.cost+1+perEdge d*(n+2)+1)

def roofWork (d : Bool) (n : ℕ) :=
  bufferWork d n+1+HullScan.start.cost+1+(HullScan.scanOverhead+2*HullScan.pushUnit)*(3*(n+2))+1

structure LocalRoof (s : Mem) (raw roof : List Point) (base : Finset ℕ) where
  samples : List HullScan.Row
  extremes : List HullScan.Row
  inputPort : s.reg 149=sampleHead samples
  outputPort : s.reg 161=sampleHead extremes
  inputList : SampleRows s.heap samples
  outputList : HullScan.HullRows s.heap extremes
  inputValue : samples.map Prod.snd=raw.reverse
  outputValue : extremes.map Prod.snd=roof
  covers : extremes⊆samples
  private_ : ∀i∈samples.map Prod.fst,i∉base
  unique : (samples.map Prod.fst).Nodup

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)

/-- The machine returns the actual local roof named by `ApplyShortcuts.apply`.
The work bound counts every lookup, source traversal, allocation, orientation
test and stack pop. The peak includes the complete window workspace. -/
theorem stage_roof (post : SplicePost was t I d p L dir l r A B es xs slots) {registers : Fin 10→Word}
    (old : Ready ⟨registers,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,room q g∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    {H : Finset Shortcut} (marks : List MarkedVertex) (rep : ApplyShortcuts.Rep S V H marks)
    (idx : Resident was d V H marks (locate es) (footprint dir l r A B es)) (equations : ∀k∈H,Equation was idx.address k) :
    ∃c : ApplyShortcuts.Cursor,c.chain=marks ∧ c.view L=post.view ∧
      let changed := apply c L
      let cuts := retain H changed.discard
      let raw := allCutSamples changed.window
      ∃u,(stageRoof d).Runs t u (roofWork d L.length) (t.size+5*L.length+3*(L.length+2)) ∧
        u.size=t.size+5*L.length+raw.length ∧ ApplyShortcuts.Rep S U cuts changed.chain ∧
        changed.roof=UpperChain (discretize post.view.patch.toFinset H) ∧
        (∀m∈changed.chain,Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address)) ∧
        ∃before : Mem,WindowInput before d (post.chain d) changed.chain (c.owners L).candidates idx.address
          (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?) ∧ MarkFrame t before ∧
          Nonempty (Prepared post room atlas before) ∧ Grows before.heap u.heap ∧
          (∀j : Reg,j.val<149 → u.reg j=before.reg j) ∧ Nonempty (LocalRoof u raw changed.roof before.heap.keys) := by
  obtain ⟨c,shape,view,a,one,size,width,⟨before,input,oldFrame,prepared,grow,ports,⟨buf⟩⟩,rep',attached⟩ :=
    stage_buffer post old legal atlas arcs private_ uniq marks rep idx equations
  obtain ⟨u,rows,two,frame,top,chain,geom,subset_,rawHead,regs⟩ :=
    HullScan.scan_stack a buf ((ports _ (by decide)).trans input.null) ((ports _ (by decide)).trans input.zero)
  have members : rows⊆buf.rows := by simpa using subset_.subset
  have us : u.size=a.size := congrArg Finset.card frame.1
  have unchanged : Grows before.heap u.heap := by
    refine ⟨fun _ live => frame.1 ▸ grow.1 live,?_⟩
    intro i live f
    exact (frame.2 _ _ (.inl fun hit => buf.private_ i hit live)).trans (grow.2 i live f)
  have semantic := ((c.owners L).array_correct (c.correct L (shape ▸ rep)) (view ▸ post.valid) legal.shrinking (shape ▸ rep).separate).1
  have roofEq : (apply c L).roof=UpperChain (discretize post.view.patch.toFinset H) := semantic.trans
    (congrArg (fun v : SpliceView => UpperChain (discretize v.patch.toFinset H)) view)
  have cap := Nat.mul_le_mul_left (HullScan.scanOverhead+2*HullScan.pushUnit) width
  refine ⟨c,shape,view,u,(Routine.seq_runs 5 one two).mono ?_ (by omega),by omega,rep',roofEq,?_,before,input,oldFrame,prepared,unchanged,
    fun i low => (regs i low).trans (ports i (by omega)),⟨⟨buf.rows,rows,rawHead,top,frame.copyPending buf.stored,chain,buf.values,geom,members,buf.private_,buf.distinct⟩⟩⟩
  · dsimp only [roofWork,bufferWork];omega
  · intro m mem
    obtain ⟨r⟩ := attached m mem
    have protect {i j w} (other : j≠6) (rd : read a.heap i j=some w) : read u.heap i j=some w := (frame.2 i j (.inr other)).trans rd
    exact ⟨⟨r.room,r.book,r.record,protect (by decide) r.root,protect (by decide) r.ptr,protect (by cases d <;> decide) r.mark,
      protect (by decide) r.column,protect (by decide) r.owner,fun h => by obtain ⟨j,rd⟩ := r.direct h;exact ⟨j,protect (by decide) rd⟩⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
