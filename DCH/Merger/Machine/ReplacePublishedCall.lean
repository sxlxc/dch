module

public import DCH.Merger.Machine.ReplaceErasedCommit

/-! Run the certificate splice, boundary comparison, scheduled bridge
repair and public report in one call. The old and new visit counts
are the lengths of the very same phase patch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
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


def finishSites (d : Bool) : Routine (R+R) F :=
  .seq 5 (commitHeads d) (dropSites.bank R)

def finishCost (m z : ℕ) := 206*m+212*z+126

def appendPublication (d : Bool) (Q : Routine Width F) : Routine Width F :=
  appendRepairs d (.seq 5 Q ((finishSites d).bank (R+R)))

structure PublicReturn (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (Q : Routine Width F)
    (base : WorkingStore) (res : CallResult (wideInterface Q).machine.State) (loc : LocatorTable) : Prop where
  executes : (wideInterface Q).evaluates (Q.state Q.first base) res
  renewed : post.Renewed res.state.heap room dir addr
  valid : loc.Valid (J)
  readable : ∀q∈(J).visible,(wideInterface Q).read res.state (loc.locate q)=some q
  points : ∀q∈(J).points,loc.locate q=post.loc q
  report : res.output=(I.report (J)).map loc.locate
  stable : ∀q∈I.visible,q∈(J).visible → loc.locate q=locate es q
  bases : (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base))

structure Published (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) (ent : BridgeEntry post prior v room)
    (dir : ℕ) (addr : Tagged→ℕ) (old : Ray→Option RayRow) (h : Storage) : Prop where
  trace : ∃k lost born,x.current k.heap ∧ ent.Boundaries (withoutSites s k x.dead) dir addr x.pub ∧
    Committed I (J) d (withoutSites s k x.dead) k x.P x.prev x.stamps x.pub lost born ∧
    (∃input : ent.MarkedDelta k dir addr old lost born,input.Returned h) ∧
    h.keys.card+I.eventSet.card+5+(bankIds post.bank).length+born.length+patch.old.localPart.live.records.length=s.size+(J).eventSet.card

theorem PreparedWindow.finish (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr x.pub) (layout : ent.CommitLayout dir addr x.P x.prev x.stamps)
    (safe : Droppable x post room dir addr)
    {phaseWork bank limit} (budget : PublicationBudget patch.old.localPart.live.records.length
      patch.window.live.records.length phaseWork bank limit)
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (Q : Routine Width F) (base : WorkingStore) {work peak}
    (prefix_ : Q.Runs base ((s.extend inner).extend outer) work peak) :
    let program := appendPublication d Q
    let m := patch.old.localPart.live.records.length
    let z := patch.window.live.records.length
    ∃res loc, PublicReturn post room dir addr program base res loc ∧ Published x ent dir addr old res.state.heap ∧
      res.time+repairPotential (J) next csp≤work+1+(headCost+finishCost m z)+repairPotential I sel csp+
        repairConstant csp*(1+L.length+res.output.length) ∧
      res.peak≤max (max peak (s.size+m+z)) (s.size+4+res.output.length) := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨k,lost,born,publish,site,pass,_⟩ := x.publish tab.legal legal gp gp' ex ex' budget inner
  obtain ⟨u,drop_,count,live,shorter,remaining_⟩ := safe.release pass rows site
  obtain ⟨input,fingers⟩ := shorter.marked remaining_ rep legal gp ex packet layout
  have size : k.size=s.size := congrArg Finset.card pass.keys
  have finish : (finishSites d).Runs (s.extend inner) (u.extend k.reg)
      (headCost+finishCost patch.old.localPart.live.records.length patch.window.live.records.length)
      (s.size+patch.old.localPart.live.records.length+patch.window.live.records.length) := by
    have pair := Routine.seq_runs (5 : Fin (R+R)) publish (dropSites.bank_runs k.reg drop_)
    exact pair.mono (by unfold publishCost finishCost;omega) (by omega)
  have first_ := Routine.seq_runs (5 : Fin Width) prefix_ ((finishSites d).bank_runs outer finish)
  obtain ⟨res,loc,exec,renewed,back,valid,readable,points,report,stable,bases,bill,height,space⟩ :=
    input.return_call rep legal gone gp gp' ex ex' packet marks fingers sel next keep csp k.reg outer _ base first_
  refine ⟨res,loc,⟨exec,renewed,valid,readable,points,report,stable,bases⟩,
    ⟨u,lost,born,live,remaining_,shorter,⟨input,back⟩,?_⟩,bill,?_⟩
  · exact (congrArg (· + patch.old.localPart.live.records.length) space).trans
      ((Nat.add_right_comm _ _ _).trans (congrArg (· + (J).eventSet.card) count))
  · exact height.trans (max_le_max le_rfl (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.le.intro count) _) _))


end DCH.Merger.Physical.PaperReplace
