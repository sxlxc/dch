module

public import DCH.Merger.ReestablishFringeInput
public import DCH.Merger.Machine.MixedGuardPair
public import DCH.Merger.ReestablishMixedCall
import Mathlib.Tactic

/-! Native guard search and local packet traversal shared by the cases of the second phase. -/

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

theorem fringe_packet {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (m : Memory)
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
    {priorTab : CandidateTable V} (prior : Opposite (K:=K) priorTab archive.bands)
    (innerSpaced : SpliceView.SpacedOn S K (fields prior.selections prior.crossings) (reverseZone S V G))
    (revApart : (prior.selections : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G (fields prior.selections prior.crossings))
    (belongs : ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode switchedPair)
      ⟨beginPair,m.regs,m.heap⟩ ⟨endPair,n.regs,n.heap⟩ 215 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
      Choice false archive.certs archive.equalities l.1 v.old.1 p ∧ Choice true archive.certs archive.equalities r.1 v.old.1 q ∧
      let slab := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (sort : slab.points.Pairwise fun i j => i.1<j.1) (limit : ℕ),
        arr.keys.size=slab.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1, (slab.store sort).vertical x=arr.vertical x) ∧
        Nonempty (FringeInput part prior v l r T) ∧ Sites.Repaired part arr (edit.packetArray back) tab K csp limit ∧
        215+slab.work+4*slab.points.length+v.fresh.length+limit ≤ archive.energy+156*v.fresh.length+10565+3*(∑ z∈S, (phase S V archive.selected z).credit csp) := by
  obtain ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,lp,rq,_,_⟩ := pair archive loc xs ys m edit left right shown different cuts ld rd ptrL ptrR leftRow rightRow srcL srcR idxL idxR before after_ apart spacing
  obtain ⟨arr,sort,limit,rows,vertical,run,bound⟩ := part.packet_run edit left right lp rq oldGP oldDis gp dis cuts shrunk owners owned separate apart spacing domains cursor back tab csp large oldCuts (fields prior.selections prior.crossings) prior.selections innerSpaced revApart marks belongs
  have dom (x : ℝ) (inSite : x∈Icc p.point.1 q.point.1) := domains x ⟨part.before.order.trans inSite.1,inSite.2.trans part.after.order⟩
  let h : FringeInput part prior v l r T := ⟨edit,left,right,ld,rd,lp,rq,oldGP,oldDis,gp,dis,cuts,oldCuts,shrunk,dom,owners,owned,separate,apart,spacing,revApart,innerSpaced,marks,belongs⟩
  exact ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,lp,rq,arr,sort,limit,rows,vertical,⟨h⟩,run,by omega⟩

end DCH.Merger.Physical.GuardSelect
