module

public import DCH.Merger.Machine.ReplaceGuardRegistry

/-! A surviving site uses its old guard. Every other guard is
one of the two cells allocated on the actual miss branch. This gives
injectivity and the right to use the guard as scratch storage. -/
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

variable {owners : Point→OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {cost : ℕ} {u : Mem}
local notation "inner_" => interior patch.window.live
local notation "prev_" => patch.old.localPart.live
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "cur_" => headTo stop oldRows
local notation "known_" => knownOwners I owners
local notation "batch_" => BatchResult d cur_ stop s inner_ edges known_ u items cost

local notation "ran_" => BatchResult d cur_ stop v inner_ edges known_ u items cost
local notation "result_" => crossReturn t u
local notation "updated_" => publishedPairs I owners items
local notation "pub_" => publicEvent updated_

variable {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {faces : Point→EndRow}
  {D : Set Point} {loc inc : Point→ℕ}
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) (guardOf d selected owners) whole start priorRows P D loc inc d
local notation "guards_" => guardOf d selected updated_
local notation "active_" => first::after_.records
local notation "right_" => patch.window.live.rightCrossings
local notation "keys_" => patch.low::patch.window.live.records

local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "orig_" => guardOf d selected owners
local notation "protected_" => ent.ProtectedEvents dir addr
local notation "freshIds_" => batchIds known_ items inner_
local notation "private_" => post.archivePrivate room dir addr pub_

theorem WindowGeometry.slot_origin (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (run : ran_)
    {z} (mz : z∈active_) :
    (registered I d (ownerKey z) ∧ guards_ (ownerKey z)=orig_ (ownerKey z)) ∨
      ∃q∈inner_,known_ q=none ∧ ownerKey z=.inr q ∧ guards_ (ownerKey z)=(items q).owners.cell d := by
  cases z with
  | selected c => exact .inl ⟨upperVertices_subset _ c.rays.vertex,rfl⟩
  | equality g =>
    have now := x.new_guard legal gp' ex' mz
    by_cases present : finiteTag g.point∈finiteTags I
    · exact .inl ⟨present,by simp [guardOf,publishedPairs,ownerKey,present]⟩
    have born := Finset.mem_sdiff.mpr ⟨now,present⟩
    obtain ⟨q,mq,id,_⟩ := (x.inner_births stream ok legal gp gp' ex ex' _).mp born
    have eq : q=g.point := congrArg (fun tag : Tagged => tag.point) id
    subst q
    exact .inr ⟨g.point,mq,by simp [knownOwners,present],rfl,congrArg (fun o : OwnerPair => o.cell d)
      (published_at run mq)⟩

theorem WindowGeometry.guards_unique (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (idx : index_) (run : ran_) :
    ((active_).map (fun z => guards_ (ownerKey z))).Nodup := by
  apply guards_nodup
  intro left ml right mr eq
  have origin := fun z m => x.slot_origin stream ok legal gp gp' ex ex' run (selected:=selected) (z:=z) m
  have same : ownerKey left=ownerKey right := by
    rcases origin left ml with ⟨reg,id⟩|⟨q,mq,miss,qkey,qid⟩ <;>
      rcases origin right mr with ⟨reg',id'⟩|⟨r,mr',miss',rkey,rid⟩
    · exact idx.unique _ reg _ reg' (id.symm.trans (eq.trans id'))
    · have name := id.symm.trans (eq.trans rid)
      exact (run.fresh mr' (run.cell_member miss') (name ▸ (idx.cells _ reg).live)).elim
    · have name := qid.symm.trans (eq.trans id')
      exact (run.fresh mq (run.cell_member miss) (name.symm ▸ (idx.cells _ reg').live)).elim
    · have name := qid.symm.trans (eq.trans rid)
      have points := run.separate mq mr' (run.cell_member miss) (name.symm ▸ run.cell_member miss')
      rw [qkey,rkey,points]
  cases left <;> cases right <;> simp [ownerKey,SiteEnd.point] at same ⊢ <;> rw [same]

theorem WindowGeometry.guard_ready (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (idx : index_) (run : ran_)
    (prot : protected_) (bb : ent.Boundaries result_ dir addr pub_) {z} (m : z∈active_) :
    let j := guards_ (ownerKey z)
    private_ j ∧ j∉start::priorRows.map SiteRow.addr ∧ read u.heap j 0=some .nil := by
  rcases x.slot_origin stream ok legal gp gp' ex ex' run (selected:=selected) m with
    ⟨registered_,id⟩|⟨q,mq,miss,_,id⟩
  · dsimp only
    rw [id]
    exact ⟨(idx.cells _ registered_).keep bb,idx.separate _ registered_,
      allocated_read run.alloc (idx.idle _ registered_)⟩
  · dsimp only
    rw [id]
    obtain ⟨fresh,privateRow⟩ := x.issued_private stream ok legal gp gp' ex ex' prot run mq
      (.inr ⟨miss,rfl⟩)
    exact ⟨privateRow,fun h => fresh (idx.resident h),(run.data _ mq).active.clear d⟩

theorem WindowGeometry.callback_markers (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (run : ran_) (markers : Marks v.heap P (publicEvent owners) ((prev_).records.map ownerKey) oldRows)
    (reserved : ∀i∈P,i∈v.heap.keys) :
    ∀q∈right_,(pub_ q).addr∉P ∧ Column u.heap ((pub_ q).addr,(pub_ q).column) ∧
      RefAt u.heap (pub_ q).addr := by
  intro q m
  change (publishedPairs I owners items q).publicId∉P ∧
    Column u.heap ((publishedPairs I owners items q).publicId,q.1) ∧ RefAt u.heap (publishedPairs I owners items q).publicId
  by_cases present : finiteTag q∈finiteTags I
  · have prev := (x.repeated ok legal gp gp' ex ex' m).mpr present
    obtain ⟨clear,col,ref⟩ := markers.crossing (fun _ => rfl) prev
    simp only [publishedPairs,present,↓reduceIte]
    exact ⟨clear,lift_column run.alloc col,lift_ref run.alloc ref⟩
  have mem : q∈inner_ := by
    by_contra ext
    exact present ((x.repeated ok legal gp gp' ex ex' m).mp (last_common stream m ext))
  have absent : known_ q=none := by simp [knownOwners,present]
  rw [published_at run mem]
  have fresh := run.issued mem absent (i:=(items q).owners.publicId) List.mem_cons_self
  exact ⟨fun h => fresh (reserved _ h),(run.data _ mem).column,(run.data _ mem).ref⟩

end DCH.Merger.Physical.PaperReplace
