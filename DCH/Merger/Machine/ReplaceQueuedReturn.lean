module

public import DCH.Merger.Machine.ReplaceGuardLayout

/-! From the phase guards through the public return. The window
builder, finite comparison, ray and bridge searches, release and report
all run in one program and use one side-independent potential. -/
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

def appendWindow (d : Bool) (Q : Routine Width F) :=
  appendPublication d (.seq 5 Q ((locateBuild.bank R).bank (R+R)))

def guardScale (scale : ℕ) := scale+30

private theorem budget_assembly {work scale entry phaseWork m z n : ℕ}
    (paid : work≤scale*prefixVolume entry phaseWork m z n) :
    work+1+(30*z+27)≤guardScale scale*prefixVolume entry phaseWork m z n := by
  unfold guardScale
  rw [Nat.add_mul]
  unfold prefixVolume at *
  omega

structure GuardReturn (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (s : Mem)
    (oldRows : List SiteRow) (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage) : Prop where
  trace : ∃(u : Mem) (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch u),
    plan.Assembled s oldRows x ∧ ArchiveReturn x post room dir addr h
  retained : h.keys.card+I.eventSet.card+5+(bankIds post.bank).length+
    (finiteTags (J) \ finiteTags I).card+patch.old.localPart.live.records.length=s.size+patch.window.live.records.length+(J).eventSet.card

theorem WindowPlan.Queued.return_call (q : plan.Queued s oldRows)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr plan.pub) (lay : QueueLayout plan post room dir addr oldRows)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (Q : Routine Width F) (base : WorkingStore) {work peak}
    (prefix_ : Q.Runs base ((s.extend inner).extend outer) work peak)
    (bounded : previous+work≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let program := appendWindow d Q
    let scale' := guardScale scale
    let m := patch.old.localPart.live.records.length
    let z := patch.window.live.records.length
    ∃res loc, PublicReturn post room dir addr program base res loc ∧ GuardReturn plan s oldRows post room dir addr res.state.heap ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale'≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        replacementConstant csp scale'*(1+L.length+res.output.length) ∧
      res.peak≤max peak (s.size+z+max (m+z) (4+res.output.length)) := by
  obtain ⟨u,x,build,job⟩ := q.assemble
  obtain ⟨_,tab⟩ := rep.ready
  have live := rows.live (ent.protected_events tab legal gp ex rep.events packet)
  have start := Routine.seq_runs (5 : Fin Width) prefix_
    ((locateBuild.bank R).bank_runs outer (locateBuild.bank_runs inner build))
  have prepared := job.boundaries rows live
  have sites := job.sites live lay
  obtain ⟨res,loc,out,archive,cost,height⟩ := x.return_archive rep legal gone gp gp' ex ex' packet marks
    prepared (job.commit ent lay) (job.droppable q prepared lay sites) sites
    bill (guardScale scale) previous inner outer _ base start
      (by simpa only [Nat.add_assoc] using budget_assembly bounded)
  have retained := archive.retained
  rw [job.size] at retained height
  refine ⟨res,loc,out,⟨⟨u,x,job,archive⟩,retained⟩,cost,?_⟩
  omega

end DCH.Merger.Physical.PaperReplace
