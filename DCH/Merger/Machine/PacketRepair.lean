module

public import DCH.Merger.Machine.MixedGuardPair
public import DCH.Merger.ReestablishCall
import Mathlib.Tactic

/-! From two concrete physical neighbor descriptors, run both native sign
tests and directional lookups, then start the two-sided charged scan at the single packet incidence.
The working slab and both local search views use the machine-returned guards. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSelect
open Reestablish
open PointerMachine FingerTree.Code FingerTree.Code.Flow Historical Set Overlay GuardIndex GuardSeek
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => GuardSeek.Row S V G

local notation "U" => discretize T G
local notation "D" => discretize S K

theorem packet_repair {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (m : Memory)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S) (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    {al ar : ℕ} (ptrL : m.regs 0=.ptr al) (ptrR : m.regs 6=.ptr ar)
    (leftRow : Descriptor m.heap false loc xs archive.certs archive.equalities l.1 al)
    (rightRow : Descriptor m.heap true loc ys archive.certs archive.equalities r.1 ar)
    (srcL : Thread m.heap false loc xs) (srcR : Thread m.heap true loc ys)
    (idxL : Indexed false archive.certs archive.equalities xs l.1) (idxR : Indexed true archive.certs archive.equalities ys r.1)
    (before : ∃ p∈a::archive.records, p.toRight.1≤l.1) (after_ : ∃ p∈a::archive.records, r.1≤p.toLeft.1)
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (shrunk : upperClosure T⊆upperClosure V) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T)
    (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (innerSpaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode switchedPair)
      ⟨beginPair,m.regs,m.heap⟩ ⟨endPair,n.regs,n.heap⟩ 215 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
      part.PacketRun v edit cursor back tab K csp := by
  obtain ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,lp,rq,_,_⟩ := pair archive loc xs ys m edit left right shown different cuts ld rd ptrL ptrR leftRow rightRow srcL srcR idxL idxR before after_ apart spacing
  exact ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,part.packet_run edit left right lp rq oldGP oldDis gp dis cuts shrunk owners owned separate apart spacing domains cursor back tab csp large oldCuts E Q innerSpaced revApart marks belongs⟩

end DCH.Merger.Physical.GuardSelect
