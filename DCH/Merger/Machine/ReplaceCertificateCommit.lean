module

public import DCH.Merger.Machine.ReplaceMarkedReturn
public import DCH.Merger.Machine.LostEqualityCommit

/-! Publish the certificate without clobbering the saved guards or
the handle-to-room paths. Only the two returned queue heads cross
the call boundary. Its writes on old events are confined to retired
finite columns. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

variable {k : Mem} {P : Set ℕ} {prev : ℕ} {stamps : Stamps} {pub : Point→EndRow}
local notation "fixed" => List.toFinset (Inputs.side J (!d))

def commitHeads (side : Bool) := Caller.returnMany (commitArchive side) 5 [20,42]
def headCost := Caller.manyCost R F [20,42]

structure BridgeEntry.CommitLayout (ent : BridgeEntry post prior v room)
    (dir : ℕ) (addr : Tagged→ℕ) (P : Set ℕ) (prev : ℕ) (stamps : Stamps) : Prop where
  public_ : ∀j,post.publicRow j → j∉P ∧ j≠prev ∧ j∉stamps.map Prod.snd
  rooms : ∀q,room q false∉P ∧ ∀g,room q g≠prev
  events : ∀z∈I.eventSet,addr z∉P ∧ addr z≠prev
  directory : dir∉P ∧ dir≠prev ∧ dir∉stamps.map Prod.snd

/-- Shell addresses carried by a new finite boundary before its
public equality record is linked to a queue. -/
structure BirthFaces (h : Storage) (src : Bool→List Cell) (j : ℕ) (x : ℝ) : Prop where
  pair : ∃q : Proposal,q.row=j ∧ q.edges.Meets x ∧ Sweep.SourcePair (src false) (src true) q ∧
    read h j 2=some (.ptr q.a.addr) ∧ read h j 3=some (.ptr q.b.addr) ∧
    read h j 5=some (.ptr q.c.addr) ∧ read h j 6=some (.ptr q.d.addr)

structure BridgeEntry.Boundaries (ent : BridgeEntry post prior v room)
    (s : Mem) (dir : ℕ) (addr : Tagged→ℕ) (pub : Point→EndRow) : Prop where
  frame : ent.CertificateFrame s dir addr
  fingers : ∀i,read s.heap dir (rayField i)=read v.heap dir (rayField i)
  located : ∀z∈finiteTags I,(pub z.point).addr=addr z
  born : ∀z∈finiteTags (J) \ finiteTags I,
    (pub z.point).addr∉v.heap.keys ∧ BirthFaces s.heap post.chain (pub z.point).addr z.point.1

/-- The logical result of the costed traversal of the two site segments. -/
structure Committed (I K : Inputs) (d : Bool) (s k : Mem) (P : Set ℕ)
    (prev : ℕ) (stamps : Stamps) (pub : Point→EndRow) (lost born : List Row) : Prop where
  delta : AddressedDelta I K k lost born (!d)
  stream : Stream k.heap born
  named : ∀r∈lost++born,r.1=(pub (atColumn (K.side (!d)).toFinset r.2).point).addr
  keys : k.heap.keys=s.heap.keys
  writes : CommitWrites s.heap k.heap P prev stamps (lost++born) d
  ports : ∀i : Reg,i∉[20,42] → k.reg i=s.reg i

theorem commit_heads {side : Bool} {work peak}
    (call : (commitArchive side).Runs s k work peak)
    (delta : AddressedDelta I (J) k lost born (!d)) (stream : Stream k.heap born)
    (names : ∀r∈lost++born,r.1=(pub (atColumn (Inputs.side I (!d)).toFinset r.2).point).addr)
    (keys : k.heap.keys=s.heap.keys) (writes : CommitWrites s.heap k.heap P prev stamps (lost++born) d)
    (inner : Reg→Word) :
    let out := Caller.outputs [20,42] s k
    (commitHeads side).Runs (s.extend inner) (out.extend out.reg) (headCost+work) peak ∧
      Committed I (J) d s out P prev stamps pub lost born := by
  have eq : (J).side (!d)=I.side (!d) := fixedSide ..
  refine ⟨Caller.many_run (commitArchive side) 5 [20,42] inner call,
    ⟨?_,delta.lostLinks,?_,delta.newLinks,delta.lostLabels,delta.freshLabels,delta.lostOnce,delta.freshOnce⟩,
    stream,?_,keys,writes,fun _ m => ite_eq_right m⟩
  · exact delta.lostHead
  · exact delta.newHead
  · rw [eq];exact names

variable {pass : Committed I (J) d s k P prev stamps pub lost born}

theorem Committed.removed (pass : Committed I (J) d s k P prev stamps pub lost born)
    {r} (m : r∈lost) : atColumn fixed r.2∈finiteTags I := by
  have label : atColumn fixed r.2∈finiteTags I \ finiteTags (J) := by
    rw [←pass.delta.lostLabels]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd)
      (List.mem_map_of_mem (f:=fun x : Row => (x.1,atColumn fixed x.2)) m))
  exact (Finset.mem_sdiff.mp label).1

theorem Committed.born_tag (pass : Committed I (J) d s k P prev stamps pub lost born)
    {r} (m : r∈born) : atColumn fixed r.2∈finiteTags (J) \ finiteTags I := by
  rw [←pass.delta.freshLabels]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd)
    (List.mem_map_of_mem (f:=fun x : Row => (x.1,atColumn fixed x.2)) m))

theorem Committed.fresh (pass : Committed I (J) d s k P prev stamps pub lost born)
    (rows : ent.Boundaries s dir addr pub) (r) (m : r∈born) :
    r.1∉v.heap.keys ∧ BirthFaces s.heap post.chain r.1 r.2 := by
  rw [pass.named r (List.mem_append_right _ m)]
  exact rows.born _ (pass.born_tag m)

end DCH.Merger.Physical.PaperReplace
