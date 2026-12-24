module

public import DCH.Merger.Machine.ReplaceInteriorSpace

/-! Run the interior edit through both phases and publication,
without assuming a prepared phase trace, new array, label tape, selected
working sites, crossing data, queues or a report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b}
  {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
variable {ms : List MarkedVertex} {labels : List EdgeNames}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {csp : ℕ}
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels

variable {mode : Option Stations.Guide}
local notation "threads_" => GuardInput (I:=I) (d:=d) was root l r A B es whole nameAt leftAnchor rightAnchor mode
local notation "stored_" => SlabIndex (I:=I) (d:=d) whole rv
local notation "bracketed_" => Bracketed post whole nameAt leftAnchor rightAnchor
variable {clip : ClipEntry post v G ms labels finger}
  {k : Mem} {part : whole.Local c e}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
local notation "box_" => Cursor.collect (ApplyShortcuts.LabelPass.cursor (ClipEntry.clip clip))
  (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "entry_" => entryWork box_ L.length

variable {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {base : ColumnArray (UpperChain (I.side (!d)).toFinset)} {book : StationStore} {ids : Array ℕ}
  {aux : ReverseFingers} {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ}
  {owners : Point→OwnerPair} {faces : Point→EndRow} {P : Set ℕ} {D : Set Point} {loc inc : Point→ℕ}
local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "registry_" => FaceRegistry post v room dir addr faces G
local notation "reserved_" => IncidenceSpace post room P D loc inc
local notation "orig_" => guardOf d selected owners
local notation "oldPort" => endPort orig_ (publicEvent owners) faces
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows P D loc inc d
local notation "stations_" => StationLine book nameAt oldPort whole
local notation "reversed_" => ReverseFingers.Valid aux (cells (!d) A B) faces S V G K
local notation "packetArray_" => SpliceView.Valid.packetArray (SplicePost.valid post) back

variable (post) in
theorem SplicePost.return_interior (ent : BridgeEntry post prior v room) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (idx : index_) (rows : registry_) (space : reserved_) (before : prior_)
    (line : stations_) (fixed : ids=(UpperChain S).toArray.map selected)
    (reverseFields : reversed_) (tape : OriginTape (cells (!d) A B) sta) (valid : ∀x,base.Valid x)
    (forwardFields : owns_) (known : oldLabels_) (priorFinger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1)
    (threads : threads_) (index : stored_) (br : bracketed_)
    (back : ColumnArray (UpperChain T)) (nextTab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (scale previous : ℕ) (bounded : previous≤scale*(1+L.length)) :
    let scale' := dualScale (scale+1164)
    ∃(i j : Old) (sl : whole.Local i j) (u w : SiteEnd S T G) (forward : Sites table u w)
      (reverse : Opposite (K:=K) nextTab forward.bands) (count entry effort : ℕ) (edit : ArchivePatch sl forward count),
      Nonempty (FringeInput sl rv post.view leftAnchor rightAnchor T) ∧
      (edit.low.point.1<leftAnchor.1 ∧ rightAnchor.1<edit.high.point.1) ∧
      PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) edit rv reverse entry effort csp ∧
      ∃built res tableOut image,built <:+: reverse.blocks ∧
      (∃array,∃stream : PhaseStream edit array effort,
        stream.Second post.view rv (post.valid.packetArray back) reverse ∧
        VisitedSecond stream post.view rv (post.valid.packetArray back) nextTab (aux.guard faces)
          (aux.reader v.heap d) built reverse.blocks) ∧
      RepairResult image (interiorRun (Emission edit d selected owners faces image)
        post v mode ms labels priorFinger book ids nameAt sta base valid back nextTab aux
        faces leftAnchor rightAnchor sl rv built) (interiorScratch I d entry effort L.length)
        edit post v start priorRows selected owners faces room dir addr res tableOut ∧
      res.peak≤v.size+interiorScale csp*(1+I.left.length+I.right.length+L.length) ∧
      ArchiveSpace.volume forward reverse≤12*((J).left.length+(J).right.length) ∧
      previous+res.time+dualPotential (J) d forward.selected (reverse.selections.image PointCertificate.origin)
        forward.energy reverse.energy csp scale'≤
      dualPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        dualConstant csp scale'*(1+L.length+res.output.length) := by
  obtain ⟨clip⟩ := ent.clip_entry legal br.left br.right forwardFields known priorFinger
  obtain ⟨m,i,j,sl,array,limit,started,⟨fringe⟩,run,paid⟩ :=
    clip.start legal forwardFields threads index br gp gp' ex ex' back nextTab csp large
  let box := clip.clip.cursor.collect i.point.1 j.point.1
  let charged := entryWork box L.length
  let ticks := beginWork box L.length clip.work
  obtain ⟨ord,size,ok,_⟩ := started.array
  have init : SplitArray.potential array.keys.size≤charged :=
    (box.potential array size).trans (by unfold charged entryWork;omega)
  have rev : ReverseFingers.Valid aux (post.chain (!d)) faces S V G K := by
    simpa [SplicePost.chain,patched] using reverseFields
  obtain ⟨u,w,forward,reverse,count,effort,edit,stream,second,gap,charge,built,out,tableOut,image,sub,visits,done_,bill⟩ :=
    post.return_dual ent rep legal gone gp gp' ex ex' packet marks idx rows space before line fixed
      started.first started.last fringe br.domain run paid rev (clip.renew.both ent tape) valid ok init
      (scale+1164) (previous+ticks) (start_budget bounded clip box)
  have result : RepairResult image (interiorRun (Emission edit d selected owners faces image)
        post v mode ms labels priorFinger book ids nameAt sta base valid back nextTab aux
      faces leftAnchor rightAnchor sl rv built) (interiorScratch I d charged effort L.length)
      edit post v start priorRows selected owners faces room dir addr (chargePass v.size ticks out) tableOut :=
    done_.prepend (fun body => ⟨clip,m,array,out,started,body,rfl⟩) (start_space clip box effort)
  obtain ⟨peak,stored⟩ := result.space charge stream legal gp gp' ex ex'
    forwardFields.localCut index.reverseCuts br.domain
  rw [Nat.add_assoc previous ticks] at bill
  exact ⟨i,j,sl,u,w,forward,reverse,count,charged,effort,edit,⟨fringe⟩,gap,charge,
    built,chargePass v.size ticks out,tableOut,image,sub,⟨array,stream,second,visits⟩,result,peak,stored,bill⟩

end DCH.Merger.Physical.PaperReplace
