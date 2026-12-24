module

public import DCH.Merger.Machine.ReplaceSymbolicSnapshot
import Mathlib.Tactic

/-! FindBridge on a horizontal gap needs only the two endpoint links. The native source-order test also routes both bypass directories. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

def gapCode : Code := .seq orderSources (.seq gapEnds faceGap)

private theorem gap_load {g : Bool} {x y : Cell} (ready_ : W.Ready v) (all_ : Complete Y W)
    (event : BridgeEvent (Y.side g).toFinset (Y.side (!g)).toFinset e.finish.1 e.finish.2 x.point y.point)
    (last : (W.xs g).getLast?=some x) (first : (W.xs (!g)).head?=some y)
    (apart : x.point.1<y.point.1) :
    Load v v gapCode (some ⟨g,x.addr,y.addr⟩) gapCode.cost := by
  obtain ⟨⟨_,mx⟩,_,my⟩ := ends_spec g (all_ g) (all_ (!g)) last first
  have gap : Gap (Y.side g).toFinset (Y.side (!g)).toFinset e.finish :=
    ⟨x.point,y.point,event,mx,my,apart⟩
  obtain ⟨u,act,ports⟩ := order_sources (ready_.threads false) (ready_.threads true)
    (ready_.headers false) (ready_.headers true) ready_.nul
  rw [flip_correct W.xs all_ g gap] at ports
  have lf : routed g false=g := by cases g <;> rfl
  have rt : routed g true=(!g) := by cases g <;> rfl
  have l : u.reg 16=.ptr (W.roots g) := by
    simpa only [lf,show header false=(16:Reg) from rfl] using
      (ports.sources false).trans (ready_.headers (routed g false))
  have r : u.reg 17=.ptr (W.roots (!g)) := by
    simpa only [rt,show header true=(17:Reg) from rfl] using
      (ports.sources true).trans (ready_.headers (routed g true))
  have ends := endpoint_words (s:=u) (ports.heap ▸ ready_.threads g) (ports.heap ▸ ready_.threads (!g)) l r
  rw [last,first] at ends
  let w := (u.put 42 (.ptr x.addr)).put 43 (.ptr y.addr)
  let z := (w.put 0 (.ptr x.addr)).put 1 (.ptr y.addr)
  have done_ : faceGap.exec w=some z := by
    simp [faceGap,Script.exec,assign,Atom.exec,Assignment.eval,w,z,Store.put]
  have run : gapCode.exec v=some z := by
    change gapEnds.exec u=some w at ends
    simp only [gapCode,Script.exec,act,Option.bind_some,ends,done_]
  refine .run run ⟨ports.heap,rfl,rfl,?_,?_⟩
  · intro i
    exact (show z.reg (header i)=u.reg (header i) by cases i <;> rfl).trans (ports.sources i)
  · intro i f
    exact (show z.reg (headReg i f)=u.reg (headReg i f) by cases i <;> cases f <;> rfl).trans
      (ports.bypasses i f)

private theorem gap_bound (f : Fin 9) : gapCode.cost≤finishToll f := by
  rw [gapCode,Script.cost,Script.cost,finishToll,GapBinding.fixedTime,gapProbe,Script.cost]
  omega

theorem gap {post : List Point} {job : Option ExecutedSearch} {arg : Option Args}
    (ready_ : C.toWorld.Ready v) (all_ : Complete Y C.toWorld) (dis : exclusive Y)
    (result : GapResult C I Y post h k job) (fit : Fits Y C.toWorld job arg) :
    ∃n,Load v v gapCode arg n ∧ n≤finishToll C.link := by
  cases job with
  | none =>
    cases arg with
    | none => exact ⟨0,.skip,Nat.zero_le _⟩
    | some => contradiction
  | some e =>
    cases arg with
    | none => contradiction
    | some a =>
      obtain ⟨isGap,ran,_⟩ := result.1 e rfl
      obtain ⟨_,g,x,y,last,first,apart,effect⟩ := result.2.2 e.finish isGap
      rw [ite_eq_left (Or.inl (show (some e).isSome=true from rfl))] at effect
      obtain ⟨l,r,left,right,out,inc,_⟩ := effect.slots
      have event : BridgeEvent (Y.side g).toFinset (Y.side (!g)).toFinset
          e.finish.1 r.point x.point y.point := out.event
      rw [right] at event
      have mx : x∈C.xs g := List.mem_of_mem_getLast? last
      have my : y∈C.xs (!g) := List.mem_of_mem_head? first
      rw [same all_ dis (show Supplied Y C.toWorld e a from fit) ran mx my left right out inc]
      exact ⟨_,gap_load ready_ all_ event last first apart,gap_bound C.link⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
