module

public import DCH.Merger.Machine.ReplaceHousedArchive
public import DCH.Merger.Machine.ReplaceSlabCall

/-! The same published heap is a source image for the next call. This proof retains the input-independent owner and marked directory invariants. -/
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

/-- Keep the actual crossing reply queue that supplied the returned faces.
It is consumed again by the station writer. -/
def RepairTrace.Recovered (r : RepairTrace x) (owners : Point→OwnerPair) (faces : Point→EndRow) :=
  ∃tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) r.slice.edit,
    tr.Valid x.post x.v u.start u.rows u.selected u.owners u.faces x.room s.dir s.addr r.res.state.heap ∧
    tr.Wrote r.proposals x.t r.res ∧ owners=publishedPairs I u.owners tr.items ∧ faces=tr.plan.nextFaces

def RepairTrace.HousedAfter (r : RepairTrace x) (img : SourceImage (J)) :=
  img.heap=r.out.state.heap ∧ img.root=s.root ∧ img.l=s.l ∧ img.r=s.r ∧ img.dir=s.dir ∧
  img.A=x.post.chain false ∧ img.B=x.post.chain true ∧ img.room=x.room ∧
  (∀q∈(J).points,locate img.es q=r.loc.locate q) ∧
  (∀a∈I.eventSet,a∈(J).eventSet → img.addr a=s.addr a) ∧
  ∃rows owners faces,Housed img d r.slice.forward u.start rows u.selected owners faces ∧
    r.Recovered owners faces

theorem RepairTrace.Checked.housed (ok : r.Checked lo hi csp) (run : r.Runs handle lo hi reuse)
    (resident : u.Resident s) (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) :
    ∃img,r.HousedAfter img := by
  have rep := resident.bridge
  unfold SourceImage.links at rep
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨ent⟩ := ok.start.entry
  obtain ⟨tr,trace,wrote⟩ := ok.main.transfer
  obtain ⟨arr,stream,_⟩ := ok.second
  obtain ⟨z,batch,k,lost,born,es',dest,now,next,fin⟩ := trace.final_rows
  have supplied := rep.bases policy x.post.packetPoints run.init.bases
  have input := resident.rows.owner_input ent rep legal supplied ok.start.index placement
  have prot := ent.protected_events tab legal gp ex rep.events ok.start.bases
  have fresh := trace.issues stream tab.legal legal gp gp' ex ex' prot
  have valid := fin.housed ent resident.eqs fresh input ok.start.registry
    ok.start.marked.resident.directory.links legal gone gp' ex'
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun q m => (fin.agree _ m).trans
    (ok.main.points q m).symm,fin.keep,_,_,_,valid,tr,trace,wrote,rfl,rfl⟩

theorem RepairTrace.Checked.all_stable (ok : r.Checked lo hi csp) (resident : u.Resident s)
    {img} (after_ : r.HousedAfter img) {q} (old : q∈I.points) (live : q∈(J).points) :
    locate img.es q=locate s.es q := by
  have rep := resident.bridge
  unfold SourceImage.links at rep
  have same := (x.post.allHandles q (rep.coordinates.mpr old)).1
  obtain ⟨_,_,_,_,_,_,_,_,agree,_⟩ := after_
  exact (agree _ live).trans ((ok.main.points _ live).trans same)

/-- One execution from the supplied handle through the returned directory.
The remaining persistent components are the clipped tapes, station and
guard links, reverse fingers, and marker spacing. -/
theorem Slab.Resident.replace_housed (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)),
      r.Runs (locate s.es p) lo hi reuse ∧ r.Checked lo hi csp ∧ r.HousedAfter img ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read r.out.state (r.loc.locate q)=some q) ∧
      r.out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      r.out.time+r.potential csp≤u.potential csp+slabConstant csp*(1+L.length+r.out.output.length) ∧
      r.out.peak≤s.heap.keys.card+slabPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,run,checked,_,table,read_,out,same,cost,peak⟩ :=
    resident.replace legal gone gp gp' ex ex' inside policy large
  obtain ⟨img,after_⟩ := checked.housed run resident placement legal gone gp gp' ex ex' policy
  exact ⟨x,r,img,run,checked,after_,table,read_,out,same,fun _ => checked.all_stable resident after_,cost,peak⟩

end DCH.Merger.Physical.PaperReplace
