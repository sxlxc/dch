module

public import DCH.Merger.Machine.ReplaceWindowFaces

/-! Reusable face data in the old archive and the physical layout
on return from the crossing callbacks. The proof rules out the
deleted source shell in each exterior edge. -/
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

local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point
local notation "live_" => patch.window.live
local notation "updates_" => updatedFaces lo_ hi_ faces (faceMap items)
local notation "hull_" => post.chain false++post.chain true

structure FaceRegistry (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (faces : Point→EndRow)
    (G : Finset Shortcut) : Prop where
  cols : ∀q,(faces q).column=q.1
  edges : ∀g : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G,Facing g (faces g.point).pair
  stored : ∀q,finiteTag q∈finiteTags I → (faces q).Stored v.heap
  privacy : ∀q,finiteTag q∈finiteTags I → ReservedRow post v room dir addr (faces q).addr
  shells : ∀q,finiteTag q∈finiteTags I → ∀z∈(faces q).edge,z.1∈cells d A B ∧ z.2∈cells d A B

local notation "registry_" => FaceRegistry post v room dir addr faces G

theorem live_source (post : SplicePost was t I d p L root l r A B es xs slots)
    (gone : p∉(J).points) {c : Cell} (before : c∈cells d A B) (now : c.point∈upperVertices T) :
    c∈post.chain false++post.chain true := by
  have hit := upperVertices_subset _ now
  have mem : c.point∈(J).points := by
    cases d
    · exact Finset.mem_union_left _ hit
    · exact Finset.mem_union_right _ hit
  have keep := post.keep_shell before (fun eq => gone (eq ▸ mem))
  cases d
  · exact List.mem_append_left _ keep
  · exact List.mem_append_right _ keep

theorem FaceRegistry.carry_sources (rows : registry_) (gone : p∉(J).points)
    {g : EdgeEquality S T G} (old : finiteTag g.point∈finiteTags I)
    (facing : Facing g (faces g.point).pair) :
    ∀z∈(faces g.point).edge,z.1∈hull_ ∧ z.2∈hull_ := by
  intro z mz
  have ed := rows.shells _ old _ mz
  have eq : (faces g.point).edge=some z := mz
  rw [EndRow.pair,eq] at facing
  have edge : Adjacent (upperVertices T) z.1.point z.2.point := facing.1
  exact ⟨live_source post gone ed.1 edge.1,live_source post gone ed.2 edge.2.1⟩

theorem WindowGeometry.exterior_event (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_) {g : EdgeEquality S T G} (m : SiteEnd.equality g∈active_)
    (outside : ¬(lo_<g.point.1 ∧ g.point.1<hi_)) : finiteTag g.point∈finiteTags I := by
  have off : x.view.Outside g.point.1 := by
    rcases le_or_gt g.point.1 lo_ with le|gt
    · exact .inl ⟨x.left,x.low,le.trans_lt bracket.1⟩
    · exact .inr ⟨x.right,x.high,bracket.2.trans_le (le_of_not_gt fun lt => outside ⟨gt,lt⟩)⟩
  let src := previousEdge x.edit g off
  have range : g.point.1∈Set.Icc a.point.1 b.point.1 := by
    rcases List.mem_cons.mp m with here|m
    · rw [show g.point=a.point from (congrArg SiteEnd.point here).trans x.sameLow]
      exact ⟨le_rfl,x.width.le⟩
    · have h := after_.record_range _ m
      rw [x.sameLow,x.sameHigh] at h
      exact ⟨h.1.le,h.2⟩
  obtain ⟨left,right⟩ := x.dom _ range
  refine Finset.mem_filter.mpr ⟨(finite_member ok gp ex d (z:=finiteTag g.point) rfl).mpr ?_,rfl⟩
  exact ⟨((upperHull_iff_graph_or_ray g.point).mp src.front).resolve_right (fun ray => ray.2.1 left),
    ((upperHull_iff_graph_or_ray g.point).mp ((front_unchanged x.cutsOld src.inner).mp src.facing)).resolve_right
      (fun ray => ray.2.1 (span_before legal.shrinking right))⟩

theorem WindowGeometry.face_layout (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (gone : p∉(J).points) (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (rows : registry_)
    (prot : protected_) (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_)
    (bb : ent.Boundaries result_ dir addr pub_) {g : EdgeEquality S T G} (m : SiteEnd.equality g∈active_) :
    let f := updates_ g.point
    f.Stored u.heap ∧ private_ f.addr ∧ ∀z∈f.edge,z.1∈hull_ ∧ z.2∈hull_ := by
  dsimp only
  by_cases within : lo_<g.point.1 ∧ g.point.1<hi_
  · have mem := x.complete_face gp' ex' within
    rw [updated_at_inner faces run mem]
    have got := (run.data _ mem).face
    exact ⟨got.stored,(x.issued_private stream ok legal gp gp' ex ex' prot run mem (.inl rfl)).2,
      got.sources (src:=post.chain) (pair _ mem)⟩
  · have before := x.exterior_event ok legal gp ex bracket m within
    have new := x.all_edges gp' ex' legal bracket rows.edges ent pair hit run g
    simp only [updatedFaces,within,↓reduceIte] at new ⊢
    exact ⟨EndRow.allocated run.alloc (rows.stored _ before),(rows.privacy _ before).keep bb,
      rows.carry_sources gone before new⟩

end DCH.Merger.Physical.PaperReplace
