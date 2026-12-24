module

public import DCH.Merger.Machine.ReplaceSlabCost

/-! From a resident interior slab and a caller packet to the ordered report. Both directions use the same execution relation and constants. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

/-- The charge pays for the source edit, both certificate scans and the
publication of the new chain. The returned guard archive and the renewed
source image are on the very same heap as the report. -/
theorem Slab.Resident.replace (resident : u.Resident s)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i)
    (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x),
      r.Runs (locate s.es p) lo hi reuse ∧ r.Checked lo hi csp ∧
      x.post.Renewed r.out.state.heap x.room s.dir s.addr ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read r.out.state (r.loc.locate q)=some q) ∧
      r.out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      r.out.time+r.potential csp≤u.potential csp+slabConstant csp*(1+L.length+r.out.output.length) ∧
      r.out.peak≤s.heap.keys.card+slabPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,read_,ok_⟩ := resident.open_slab legal gone ex ex' gp inside.1 policy
  obtain ⟨ent⟩ := ok_.entry
  have threads := resident.guard_input inside
  obtain ⟨i,j,part,a,b,forward,reverse,n,entry,effort,edit,fringe,gap,bill,built,res,loc,proposals,sub,second,main,peak,space,paid⟩ :=
    x.post.return_interior ent resident.bridge legal gone gp gp' ex ex' ok_.bases ok_.cleared ok_.index
      ok_.registry ok_.reserve ok_.marked resident.stations resident.fixed resident.fingers resident.tape
      u.valid resident.marks.geometry resident.labels x.finger threads resident.spacing ok_.bracket
      x.back x.next csp large prefixScale (prefixAllowance d L.length) (prefix_paid _ _)
  obtain ⟨clip,k,array,tail,found,passes,cost⟩ := main.executes
  let patch : RepairSlice x := ⟨i,j,part,a,b,forward,reverse,n,edit⟩
  let r : RepairTrace x := ⟨patch,entry,effort,built,clip,res,loc,proposals⟩
  have run : r.Runs (locate s.es p) lo hi reuse :=
    ⟨read_,clip.extents resident.marks legal,k,array,tail,found,passes,cost⟩
  exact ⟨x,r,run,⟨ok_,fringe,gap,bill,second,sub,main,space⟩,main.renewed,main.valid,main.readable,main.report,
    main.stable,run.paid paid,run.peak peak⟩

end DCH.Merger.Physical.PaperReplace
