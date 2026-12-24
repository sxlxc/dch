module

public import DCH.Merger.Machine.ReplaceSymbolicControls
import Mathlib.Tactic

/-! The gap guard swaps the two headers if needed, tests for a separated pair and runs the native slab test only on that branch. -/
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

private theorem gap_test {d : Bool} {pre post L : List Point} {job : Option ExecutedSearch}
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) (lg : C.lo.map Cell.point=pre.getLast?)
    (rg : C.hi.map Cell.point=post.head?)
    (ready_ : C.toWorld.Ready v) (all_ : Complete (I.replace d p L) C.toWorld)
    (result : GapResult C I (I.replace d p L) post h k job) :
    Tested v gapGate job.isSome := by
  let J := I.replace d p L
  let g := flipFor (C.xs false) (C.xs true)
  obtain ⟨u,orient,ports⟩ := order_sources (ready_.threads false) (ready_.threads true)
    (ready_.headers false) (ready_.headers true) ready_.nul
  have lf : routed g false=g := by cases g <;> rfl
  have rf : routed g true=(!g) := by cases g <;> rfl
  have left : u.reg 16=.ptr (C.roots g) := by
    simpa only [lf,show header false=(16:Reg) from rfl] using
      (ports.sources false).trans (ready_.headers (routed g false))
  have right : u.reg 17=.ptr (C.roots (!g)) := by
    simpa only [rf,show header true=(17:Reg) from rfl] using
      (ports.sources true).trans (ready_.headers (routed g true))
  have n := (ports.publicRegs 5 (by decide)).trans ready_.nul
  obtain ⟨w,detect_,heap,flag,hold⟩ := GapBinding.detect_run (ports.heap ▸ ready_.threads g)
    (ports.heap ▸ ready_.threads (!g)) left right n
  have keep : w.heap=v.heap := heap.trans ports.heap
  have nw := (hold 5 (by decide)).trans n
  by_cases yes : GapBinding.domain (C.xs g) (C.xs (!g))
  · have go : (Comparison.equal 18 5).target w=some false := by simp [Comparison.target,nw,flag.mpr yes]
    obtain ⟨x,ea,y,eb,apart⟩ := yes
    obtain ⟨edge,z,adj,ls,rt,_,event,hit,_,active,_⟩ := probe_separated legal gone cut g w
      (keep ▸ ready_.threads g) (keep ▸ ready_.threads (!g)) (all_ g) (all_ (!g))
      ea eb apart C.lo C.hi lg rg
      ((hold 1 (by decide)).trans ((ports.publicRegs 1 (by decide)).trans ready_.gl))
      ((hold 3 (by decide)).trans ((ports.publicRegs 3 (by decide)).trans ready_.gh)) nw
      ((hold 19 (by decide)).trans ((ports.publicRegs 19 (by decide)).trans ready_.zero))
      ((hold 16 (by decide)).trans left) ((hold 17 (by decide)).trans right)
      (keep ▸ ready_.lv) (keep ▸ ready_.hv)
    obtain ⟨⟨_,last⟩,_,first⟩ := ends_spec g (all_ g) (all_ (!g)) ea eb
    have assigned := gap_assigned J g last first apart adj ls rt
    have owner : gapPartner J edge := ⟨adj,assigned.2.2,g,x.point,y.point,event,last,first,apart⟩
    refine ⟨z,by simp only [gapGate,Script.exec,orient,Option.bind_some,detect_,go,
      Bool.false_eq_true,ite_false,hit],?_⟩
    rw [active,(result.2.2 edge owner).1]
    split <;> rename_i good <;> simp [good]
  · have off : w.reg 18=.nil := not_not.mp (flag.not.mpr yes)
    have halt : (Comparison.equal 18 5).target w=some true := by simp [Comparison.target,nw,off]
    have none_ (edge : Point×Point) (m : gapPartner J edge) : False := by
      obtain ⟨rev,gap⟩ := m.2.2
      have ordered : g=rev := flip_correct C.xs all_ rev gap
      exact yes (ordered ▸ source_gap_of_gap C.xs all_ rev gap)
    exact ⟨w,by simp only [gapGate,Script.exec,orient,Option.bind_some,detect_,halt,ite_true],
      by simp [off,(result.2.1 none_).2]⟩

private theorem price (f : Fin 9) (b : Bool) :
    charge ⟨.nil,[],true⟩ gapCode b 0≤finishToll f := by
  have small : orderSources.cost+gapEnds.cost≤120 := by decide
  change gapGate.cost+1+0+(if b then gapCode.cost else 0)≤_
  simp only [gapGate,gapCode,Script.cost,finishToll,GapBinding.fixedTime]
  split <;> omega

theorem Decisions.last {d : Bool} {pre post L : List Point} {job : Option ExecutedSearch}
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) (lg : C.lo.map Cell.point=pre.getLast?)
    (rg : C.hi.map Cell.point=post.head?)
    (ready_ : C.toWorld.Ready v) (all_ : Complete (I.replace d p L) C.toWorld)
    (result : GapResult C I (I.replace d p L) post h k job) :
    ∃n,Decisions v ⟨.nil,[],true⟩ [job.isSome] n ∧ n≤finishToll C.link :=
  ⟨_,.step .gap (gap_test legal gone cut lg rg ready_ all_ result) .done,price _ _⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
