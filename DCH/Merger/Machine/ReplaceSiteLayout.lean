module

public import DCH.Merger.Machine.ReplaceSharedFrame

/-! Private records and current faces in the successor certificate.
Every marked occurrence on a bracketed historical slice denotes
a genuine finite event, for either orientation of the inputs. -/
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

variable {x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s}
  {k : Mem} {dest : Tagged→ℕ} {h : Storage}
local notation "rows_" => x.w.before++x.middle++x.w.after_
local notation "keys_" => List.map (fun z => x.owner (ownerKey z)) (first::after_.records)
local notation "frame_" => SharedFrame post k.heap h room dir addr dest born x.pub
local notation "pass_" => Committed I (I.replace d p L) d (withoutSites s k x.dead) k x.P x.prev x.stamps x.pub lost born

def SiteUses (row : SiteRow) (j : ℕ) := j=row.addr ∨
  ∃a b,row.ends=some (a,b) ∧ (j=a.addr ∨ j=b.addr)

structure SiteLayout (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  header : post.archivePrivate room dir addr x.pub x.start
  rows : ∀v∈x.retained,∀j,SiteUses v j → post.archivePrivate room dir addr x.pub j
  owners : ∀j∈(first::after_.records).map (fun z => x.owner (ownerKey z)),
    post.archivePrivate room dir addr x.pub j ∨ ∃q∈(J).points,j=room q true
  sources : ∀v∈x.retained,∀a b,v.ends=some (a,b) → ∀e∈[a,b],∀pair∈e.edge,
    pair.1∈post.chain false++post.chain true ∧ pair.2∈post.chain false++post.chain true
  domain : ∀q∈(J).points,q∈x.D ∧ x.inc q=room q true

theorem Committed.isolated (pass : pass_) {j} (m : post.archivePrivate room dir addr x.pub j) :
    post.SitePrivate room dir addr born j := by
  refine ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,?_⟩
  intro hit
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp hit
  exact m.2.2.2.2 _ (pass.born_tag mr) (pass.named r (List.mem_append_right _ mr))

theorem WindowGeometry.crossing (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {key} (mk : key∈after_.records.map ownerKey) {q} (m : q∈crossingOf key) :
    finiteTag q∈finiteTags (J) := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mk
  cases z with
  | selected => simp [ownerKey,crossingOf] at m
  | equality g =>
    obtain rfl : g.point=q := by simpa [ownerKey,crossingOf] using m
    have range := after_.record_range _ mz
    rw [x.sameLow,x.sameHigh] at range
    obtain ⟨one,two⟩ := x.dom g.point.1 ⟨range.1.le,range.2⟩
    refine Finset.mem_filter.mpr ⟨(finite_member legal.result gp ex d (z:=finiteTag g.point) rfl).mpr ?_,rfl⟩
    rw [fixedSide]
    exact ⟨((upperHull_iff_graph_or_ray g.point).mp g.front).resolve_right (fun ray => ray.2.1 one),
      ((upperHull_iff_graph_or_ray g.point).mp ((front_unchanged x.cuts g.inner).mp g.facing)).resolve_right
        (fun ray => ray.2.1 two)⟩

end DCH.Merger.Physical.PaperReplace
