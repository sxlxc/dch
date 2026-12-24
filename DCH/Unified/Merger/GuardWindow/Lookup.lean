module

public import DCH.Unified.Merger.GuardWindow.Indexed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


open Budget
open Set Overlay Historical GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {v : SpliceView}
local notation "Cert" => PointCertificate S V G
local notation "Eqn" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
variable {Q : Finset (PointCertificate S V G)} {X : Finset (EdgeEquality S V G)}

variable {tab : CandidateTable S} {a b : SiteEnd S V G} {archive : Sites tab a b}
    {loc : SiteEnd S V G → ℕ}

/-- The segment includes both real bounding records. A missing neighbor
leaves that side of the interval open to the end of the site thread. -/
theorem locateGuardWindowRoutine_runs_indexed {s : Mem} {dir : ℕ} {row}
    {headers : List Header} {marks} {damage : Damage} {es}
    (rep : SiteIndexRep s.heap headers marks)
    (order : headers.map Header.addr = (a::archive.records).map loc)
    (lo : AnchorOrEdge archive s.heap loc false v.old.1 (s.reg 0) v.leftEnd)
    (hi : AnchorOrEdge archive s.heap loc true v.old.1 (s.reg 6) v.rightEnd)
    (root : s.reg 9 = .ptr dir) (lk : s.heap.lookup dir = some row)
    (saved : Saved.Snapshot damage s.heap (row 7) es)
    (edit : v.Valid V T) (gp : GeneralPosition (V ∪ S : Finset Point)) (dis : Disjoint V S)
    (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (archive.certs : Set Cert).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn V G (GuardIndex.fields archive.certs archive.equalities)
      (forwardZone S V G)) :
    ∃ t p q, locateGuardWindowRoutine.Runs s t 215 s.size ∧ t.heap = s.heap ∧
      t.reg 7 = GuardSeek.markWord loc p ∧ t.reg 0 = GuardSeek.markWord loc q ∧
      Gate false archive.certs archive.equalities v.old.1 v.leftEnd p ∧
      Gate true archive.certs archive.equalities v.old.1 v.rightEnd q ∧
      SiteIndexRep t.heap headers marks ∧
      List.IsInfix ((segment (a::archive.records) p q).map loc) (headers.map Header.addr) ∧
      (segment (a::archive.records) p q).length ≤ 24 ∧
      Saved.Snapshot damage t.heap (t.reg 5) es ∧ damage.bridges.card ≤ 6 ∧ es.length ≤ 12 ∧
      ∃ g z, Saved.Walk t.heap (t.reg 5) .nil g z es.length := by
  obtain ⟨p,x,left⟩ := dispatch lo apart spaced
  obtain ⟨q,y,right⟩ := dispatch hi apart spaced
  obtain ⟨t,go,eq,u,w,ev⟩ := locate_saved x y root lk saved
  have sort := ordered archive
  have nd : (a::archive.records).Nodup := sort.imp fun lt e => lt.ne (congrArg (fun z : End => z.point.1) e)
  exact ⟨t,p,q,go,eq,u,w,left,right,eq.symm ▸ rep,
    order.symm ▸ (contiguous sort p q).map loc,
    Budget.bound edit left right nd (fun z => (archive.index z).mpr) cuts gp dis sep apart,ev⟩

end DCH.Unified.Merger.GuardWindow
