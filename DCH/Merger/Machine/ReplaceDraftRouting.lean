module

public import DCH.Merger.Machine.ReplaceStreamReturn
public import DCH.Merger.Machine.LostEqualityDraftLookup

/-! Route both operands of each reversed draft through the post-splice
source image. The header, shell, base payload and room reads come from
the certificate frame and the bridge entry. -/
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


variable {x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {phaseWork : ℕ}
  {P : Set ℕ} {pub : Point→EndRow} {oldRows : List SiteRow} {stop : Word}

variable {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch}
local notation "layout_" => QueueLayout plan post room dir addr oldRows
local notation "bb_" => ent.Boundaries s dir addr plan.pub
local notation "window_" => patch.window.live
local notation "keys_" => patch.low::patch.window.live.records
local notation "allKeys_" => first::after_.records
local notation "jobs_" => drafts plan.nextFaces patch.window.live

theorem SplicePost.point_of_coord (post : SplicePost was t I d p L root l r A B es xs slots)
    {q} (m : q∈(post.chain false++post.chain true).map Cell.point) : q∈(J).points := by
  obtain ⟨_,_,next⟩ := post.staged
  simpa [Inputs.points,←next.left,←next.right,SplicePost.chain] using m

theorem QueueLayout.routing (lay : layout_) (bb : bb_) (names : ∀q∈(J).points,plan.loc q=post.loc q)
    {cell} (m : cell∈post.chain false++post.chain true) : Routing s.heap plan.loc plan.inc cell := by
  obtain ⟨g,mg⟩ : ∃g,cell∈post.chain g := (List.mem_append.mp m).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have inSet := post.point_of_coord (post.coord_mem mg)
  have name_ := (lay.domain _ inSet).2
  have handle := bb.frame.public_ _ (post.public_handle inSet)
  have shell := bb.frame.public_ _ (post.public_cell mg).1
  obtain ⟨base,data⟩ := Chain.hasPayload (ent.scene.sources g).cells mg
  have pay : HasPayload s.heap cell :=
    ⟨(shell _).trans base,base_copy data (fun f _ => bb.frame.public_ _ (post.public_cell mg).2 f)⟩
  refine ⟨pay,?_,?_,?_⟩
  · rw [names _ inSet];exact (shell _).trans (ent.scene.back g cell mg)
  · rw [name_,names _ inSet]
    exact (handle _).trans (ent.scene.slots g cell mg).first
  · rw [name_]
    exact live_at_zero (ent.allRooms _ _) (bb.frame.slots _ _ 0 (.inl (by decide)))

theorem window_key {z} (m : z∈keys_) : z∈allKeys_ := by
  have window : after_.records=patch.window.before.records++(patch.window.live.records++patch.window.after.records) := by
    simpa only [Sites.append_records] using congrArg Sites.records patch.window.same
  rw [window]
  rcases List.mem_cons.mp m with rfl|mz
  · have last := patch.window.before.last_record
    rcases List.mem_cons.mp last with eq|prior
    · exact List.mem_cons.mpr (.inl eq)
    · exact .tail _ (List.mem_append_left _ prior)
  · exact .tail _ (List.mem_append_right _ (List.mem_append_left _ mz))

theorem QueueLayout.drafts_ready (lay : layout_) (bb : bb_) (names : ∀q∈(J).points,plan.loc q=post.loc q)
    (slots_ : ∀i∈plan.P,∃q,i=room q true)
    (stored : ∀g : EdgeEquality S T G,SiteEnd.equality g∈keys_ → (plan.nextFaces g.point).Stored s.heap)
    (markers : ∀q∈(window_).rightCrossings,(plan.pub q).addr∉plan.P ∧
      Column s.heap ((plan.pub q).addr,(plan.pub q).column) ∧ RefAt s.heap (plan.pub q).addr) :
    ∀z∈jobs_,plan.DraftData s.heap z := by
  intro z m
  refine ⟨draft_ready m stored markers,?_⟩
  have clear {g : EdgeEquality S T G} (mg : SiteEnd.equality g∈keys_) : (plan.nextFaces g.point).addr∉plan.P := by
    intro h
    obtain ⟨q,id⟩ := slots_ _ h
    exact (lay.face g (window_key mg)).1.2.1 q true id.symm
  intro a b ends
  obtain ⟨left,right,ml,mr,rfl,rfl⟩ := draft_contact m ends
  refine ⟨clear ml,clear mr,?_⟩
  intro row inRow pair inPair
  have members : pair.1∈post.chain false++post.chain true ∧ pair.2∈post.chain false++post.chain true := by
    rcases List.mem_cons.mp inRow with rfl|tail
    · exact (lay.face left (window_key ml)).2 pair inPair
    obtain rfl := List.mem_singleton.mp tail
    exact (lay.face right (window_key mr)).2 pair inPair
  exact ⟨lay.routing bb names members.1,lay.routing bb names members.2⟩

end DCH.Merger.Physical.PaperReplace
