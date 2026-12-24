module

public import DCH.Merger.Machine.ReplaceGuardSlots
public import DCH.Merger.Machine.LostEqualityFaceGeometry
public import DCH.Merger.Machine.BridgeSpliceTerminals

/-! Complete the proof-only face map by retaining its two wings
and using the actual output pointers strictly inside. This also
determines the supporting edge for a crossing whose public id survived. -/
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

def faceMap (items : Point→Binding) (q : Point) : EndRow :=
  {(items q).face with column:=q.1}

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

local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point
local notation "live_" => patch.window.live
local notation "updates_" => updatedFaces lo_ hi_ faces (faceMap items)
local notation "hull_" => post.chain false++post.chain true

theorem WindowGeometry.region (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) {z}
    (m : z∈Set.Icc patch.low.point.1 patch.high.point.1) :
    InnerSpan (UpperChain S) z ∧ InnerSpan (UpperChain T) z := by
  have lower := patch.window.before.order
  have upper := patch.window.after.order
  rw [x.sameLow] at lower
  rw [x.sameHigh] at upper
  exact x.dom z ⟨lower.trans m.1,m.2.trans upper⟩

theorem WindowGeometry.complete_face (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {g : EdgeEquality S T G} (range : lo_<g.point.1 ∧ g.point.1<hi_) : g.point∈inner_ := by
  have bounds (K : Inputs) (geo : GeneralPosition K.points) (dis : exclusive K) :
      GeneralPosition ((K.side (!d)).toFinset∪(K.side d).toFinset : Finset Point) ∧
      Disjoint (K.side (!d)).toFinset (K.side d).toFinset := by
    cases d
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using geo,dis.symm⟩
    · exact ⟨geo,dis⟩
  obtain ⟨geom,sep⟩ := bounds J gp ex
  rw [fixedSide] at geom sep
  exact interior_complete _ geom sep x.cuts (fun _ m => x.region m) g
    (by rw [patch.lowColumn,patch.highColumn];exact range)

theorem updated_at_inner (faces : Point→EndRow) (run : ran_) {q} (m : q∈inner_) :
    updatedFaces lo_ hi_ faces (faceMap items) q=(items q).face := by
  have limits := interior_range m
  rw [patch.lowColumn,patch.highColumn] at limits
  simp only [updatedFaces,limits.1,limits.2,and_self,↓reduceIte]
  rw [faceMap,←(run.data _ m).face.column]
theorem WindowGeometry.all_edges (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (legal : LegalReplace I d p L)
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (before : ∀g : EdgeEquality S V G,Facing g (faces g.point).pair)
    (ent : BridgeEntry post prior v room) (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_) :
    ∀g : EdgeEquality S T G,Facing g (updates_ g.point).pair := by
  intro g
  by_cases within : lo_<g.point.1 ∧ g.point.1<hi_
  · have m := x.complete_face gp ex within
    rw [updated_at_inner faces run m]
    exact (run.data _ m).face.facing (g:=g) (ent.scene.points d) (pair _ m) (hit _ m)
  · simp only [updatedFaces,within,↓reduceIte]
    apply outside_facing x.edit x.low x.high legal.shrinking faces before
    exact (le_or_gt g.point.1 lo_).elim (fun le => .inl (le.trans_lt bracket.1))
      (fun gt => .inr (bracket.2.trans_le (le_of_not_gt fun lt => within ⟨gt,lt⟩)))

end DCH.Merger.Physical.PaperReplace
