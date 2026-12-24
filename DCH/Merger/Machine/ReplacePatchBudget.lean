module

public import DCH.Merger.Machine.ReplaceBalancedCall

/-! Get both the publication and search budgets from one phase
execution. The certificate and bridge potentials are charged together
on the heap returned by the public machine. -/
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

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}

structure PatchBudget (patch : ArchivePatch part after_ n)
    (rv : Opposite (K:=K) prevTab whole.bands) (rv' : Opposite (K:=K) nextTab after_.bands)
    (entry phaseWork csp : ℕ) : Prop where
  low : first.point=a.point
  high : last.point=b.point
  selections : PreservesSelections I (J) (whole.selected∪rv.selections.image PointCertificate.origin)
    (after_.selected∪rv'.selections.image PointCertificate.origin)
  volume : ∃bank limit, PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length
    phaseWork bank limit
  charge : entry+phaseWork+207*patch.old.localPart.live.records.length+213*patch.window.live.records.length+
      214*archivePotential S T after_.selected (rv'.selections.image PointCertificate.origin) after_.energy rv'.energy csp ≤
    214*archivePotential S V whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp+
      214*(phaseFee csp L.length+6*((csp+3)*L.length))+26*207+170*213

theorem SplicePost.patch_budget (post : SplicePost was t I d p L root l r A B es xs slots)
    (ex : exclusive I) (legal : LegalReplace I d p L)
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)} {limit}
    {leftAnchor rightAnchor : Point} (run : part.Complete post.view rv arr back nextTab leftAnchor rightAnchor csp limit)
    (paid : entry+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
      (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length) :
    ∃(start stop : SiteEnd S T G) (forward : Sites table start stop) (reverse : Opposite (K:=K) nextTab forward.bands)
      (n phaseWork : ℕ) (patch : ArchivePatch part forward n),
      (∃stream : PhaseStream patch arr phaseWork,stream.Second post.view rv back reverse) ∧
      c.point.1<e.point.1 ∧ patch.old.Reached leftAnchor rightAnchor ∧ (patch.old.low.point.1<leftAnchor.1 ∧ rightAnchor.1<patch.old.high.point.1) ∧
      PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv reverse entry phaseWork csp := by
  obtain ⟨start,stop,forward,reverse,z,k,patch,stream,width,reached,bracket,lo,hi,keep,budget,charge⟩ :=
    reestablished_selections ex post.view run post.valid legal paid
  refine ⟨start,stop,forward,reverse,z,k,patch,stream,width,reached,bracket,lo,hi,keep,⟨_,_,budget⟩,?_⟩
  simpa only [post.fresh] using charge 207 213

theorem PreparedWindow.amortized (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr x.pub) (layout : ent.CommitLayout dir addr x.P x.prev x.stamps)
    (safe : Droppable x post room dir addr)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (Q : Routine Width F) (base : WorkingStore) {work peak}
    (prefix_ : Q.Runs base ((s.extend inner).extend outer) work peak)
    (bounded : previous+work≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let program := appendPublication d Q
    ∃res loc, PublicReturn post room dir addr program base res loc ∧ Published x ent dir addr old res.state.heap ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale+
        replacementConstant csp scale*(1+L.length+res.output.length) ∧
      res.peak≤max (max peak (s.size+patch.old.localPart.live.records.length+patch.window.live.records.length))
        (s.size+4+res.output.length) := by
  obtain ⟨_,_,budget⟩ := bill.volume
  obtain ⟨res,loc,done_,published,actual,height⟩ := x.finish rep legal gone gp gp' ex ex' packet marks rows layout safe
    budget _ _ bill.selections csp inner outer Q base prefix_
  refine ⟨res,loc,done_,published,?_,height⟩
  unfold replacementPotential
  rw [fixedSide]
  apply settle_publication bill.charge bounded
  simpa only [Nat.add_assoc] using Nat.add_le_add_left actual previous

end DCH.Merger.Physical.PaperReplace
