module

public import DCH.Merger.Machine.ReplaceStreamBuild
public import DCH.Merger.Machine.ReplaceQueuedReturn

/-! One costed execution from the stream of bands through the
public return. The record operations and the pointer machine
share the guard heap. Temporary list and stack storage during
the record operations is bounded by their instruction count. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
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
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}
variable {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch} {oldRows : List SiteRow}

variable {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}

def streamScale (scale : ℕ) := guardScale (scale+2068)

def afterFeed (d : Bool) := appendWindow d (Routine.skip Width F)
abbrev StreamState (d : Bool) := (wideInterface (afterFeed d)).machine.State

def wideStart (s : Mem) : WorkingStore :=
  (s.extend (fun _ : Reg => .nil)).extend (fun _ : Fin (R+R) => .nil)

def PortStream.eval (input : PortStream) (s : Mem) (d : Bool) (res : CallResult (StreamState d)) :=
  ∃u time tail_,input.Runs s u time ∧
    (wideInterface (afterFeed d)).evaluates ((afterFeed d).state (afterFeed d).first (wideStart u)) tail_ ∧
    res=⟨tail_.state,tail_.output,time+tail_.time,max (s.size+time) tail_.peak⟩

structure StreamReturn (stream : PhaseStream patch arr phaseWork)
    (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (s : Mem)
    (oldRows : List SiteRow) (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ)
    (res : CallResult (StreamState d)) (loc : LocatorTable) : Prop where
  executes : PortStream.eval (portStream plan.owner plan.pub plan.nextFaces stream.margins stream.raw) s d res
  renewed : post.Renewed res.state.heap room dir addr
  archive : ∃u : Mem,u.size=s.size ∧
    FeedFrame (prime s (plan.owner (ownerKey patch.low)) (plan.owner (ownerKey patch.high)))
      u (targets plan.owner (drafts plan.nextFaces patch.window.live)) ∧
    GuardReturn plan u oldRows post room dir addr res.state.heap
  valid : loc.Valid (J)
  readable : ∀q∈(J).visible,(wideInterface (afterFeed d)).read res.state (loc.locate q)=some q
  points : ∀q∈(J).points,loc.locate q=post.loc q
  report : res.output=(I.report (J)).map loc.locate
  stable : ∀q∈I.visible,q∈(J).visible → loc.locate q=locate es q
  bases : (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base))
  retained : res.state.heap.keys.card+I.eventSet.card+5+(bankIds post.bank).length+
    (finiteTags (J) \ finiteTags I).card+patch.old.localPart.live.records.length=
      s.size+patch.window.live.records.length+(J).eventSet.card

private theorem stream_budget {previous scale entry w m z n size ticks : ℕ}
    (prefix_ : previous≤scale*prefixVolume entry w m z n)
    (cost : ticks≤12*size+32*z+52) (small : size≤w+168) :
    (previous+ticks)+0≤(scale+2068)*prefixVolume entry w m z n := by
  rw [Nat.add_mul]
  unfold prefixVolume at *
  omega

theorem WindowPlan.Loaded.return_call (load : plan.Loaded s oldRows) (stream : PhaseStream patch arr phaseWork)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr plan.pub) (lay : QueueLayout plan post room dir addr oldRows)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (bounded : previous≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let scale' := streamScale scale
    let m := patch.old.localPart.live.records.length
    let z := patch.window.live.records.length
    ∃res loc, StreamReturn stream plan s oldRows post room dir addr res loc ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale'≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        replacementConstant csp scale'*(1+L.length+res.output.length) ∧
      res.peak≤s.size+max (12*n+32*z+52) (z+max (m+z) (4+res.output.length)) := by
  obtain ⟨u,time,feed_,paid,size,q,ready,frame⟩ := load.run rows lay stream
  have short : n≤phaseWork+168 := stream.length ▸ stream.paid
  obtain ⟨tail_,loc,out,archive,cost,peak⟩ :=
    q.return_call rep legal gone gp gp' ex ex' packet marks ready lay bill (scale+2068) (previous+time)
      (fun _ => .nil) (fun _ => .nil) (Routine.skip Width F) (wideStart u)
      (Routine.skip_runs _) (stream_budget bounded paid short)
  have retained := archive.retained
  rw [size] at retained
  refine ⟨⟨tail_.state,tail_.output,time+tail_.time,max (s.size+time) tail_.peak⟩,loc,
    ⟨⟨u,time,tail_,feed_,out.executes,rfl⟩,out.renewed,⟨u,size,frame,archive⟩,out.valid,out.readable,
      out.points,out.report,out.stable,out.bases,retained⟩,?_,?_⟩
  · rw [Nat.add_assoc previous time] at cost
    exact cost
  · change tail_.peak≤max u.size (u.size+_+max _ _) at peak
    rw [size] at peak
    refine max_le (Nat.add_le_add_left (paid.trans (le_max_left _ _)) _)
      (peak.trans (max_le (Nat.le_add_right _ _) ?_))
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (le_max_right _ _) _

end DCH.Merger.Physical.PaperReplace
