module

public import DCH.Merger.Machine.SelectGuard
import Mathlib.Tactic

/-! Run both sign-dispatched guard searches for a concrete two-sided
interior splice. The working endpoints and their old subarchive are obtained
from the machine registers for all four combinations of old signs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSelect
open PointerMachine FingerTree.Code FingerTree.Code.Flow Historical Set Overlay GuardIndex GuardSeek
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => GuardSeek.Row S V G

abbrev switchedMid := Link.thenCode (code false) (instruction swapCode) (entry swapCode 0)
abbrev switchedPair := Link.thenCode switchedMid (code true) (start true)
abbrev beginPair := Link.left (Fintype.card (Pos prefixCode)+Fintype.card (Pos (blocks true))) (Link.left (Fintype.card (Pos swapCode)) (start false))
abbrev endPair := Link.right (Fintype.card (Pos prefixCode)+Fintype.card (Pos (blocks false))+Fintype.card (Pos swapCode)) (finish true)

theorem pair {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (m : Memory)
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
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G)) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode switchedPair)
      ⟨beginPair,m.regs,m.heap⟩ ⟨endPair,n.regs,n.heap⟩ 215 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
      Choice false archive.certs archive.equalities l.1 v.old.1 p ∧ Choice true archive.certs archive.equalities r.1 v.old.1 q ∧
      p.point.1<q.point.1 ∧ part.live.Covers archive.selected := by
  have ll := (edit.old_left_link left).2.2.1
  have rr := (edit.old_right_link right).2.2.1
  have ord : l.1<r.1 := ll.trans rr
  have span := span_between (endpoint_inner a) (endpoint_inner b) ⟨ld.1.trans ll.le,rr.le.trans rd.2⟩
  obtain ⟨inner,above⟩ := exposed_above edit left right shown different span cuts
  obtain ⟨p₀,q₀,choiceL,choiceR,_⟩ := archive.from_exposed edit left right shown different cuts ld rd before after_
  have wing (p q : End) (lp : Choice false archive.certs archive.equalities l.1 v.old.1 p)
      (rq : Choice true archive.certs archive.equalities r.1 v.old.1 q) :
      Wings v S V G p.point.1 q.point.1 := by
    have width := (lp.bound ll).trans (neg_lt_neg_iff.mp (rq.bound (neg_lt_neg rr)))
    obtain ⟨part⟩ := archive.slice ((archive.index p).mp lp.record) ((archive.index q).mp rq.record) width
    exact Sites.choice_wings part left right lp rq
  obtain ⟨u,hu,lu⟩ := before
  obtain ⟨w,hw,rw_⟩ := after_
  have ul := (archive.index u).mpr hu
  have wr := (archive.index w).mpr hw
  obtain ⟨low,ml,before_⟩ := (brackets ul).1
  obtain ⟨hi,mr,after⟩ := (brackets wr).2
  have lowL : u.point.1≤l.1 := (owner_before false u).trans lu
  have highR : r.1≤w.point.1 := (neg_le_neg_iff.mp (owner_before true w)).trans' rw_
  have highQ := neg_lt_neg_iff.mp (choiceR.bound (neg_lt_neg rr))
  obtain ⟨z,p,walkL,keepL,ptr,choiceP⟩ := run archive false loc xs m ptrL leftRow srcL idxL ll ld inner above
    ⟨u,hu,lu⟩ apart spacing (fun side p near x hx => wing p q₀ (.outside near side) choiceR x
      ⟨hx.1,hx.2.trans (ll.trans highQ)⟩ (.inl ⟨l,left,hx.2⟩))
    ⟨hi,mr,ord.le.trans (highR.trans after)⟩
  let k := (z.set 7 (.ptr (loc p))).set 0 (.ptr ar)
  have change_ : Trace (machine swapCode) (state swapCode (entry swapCode 0) z) (state swapCode (entry swapCode 1) k) 3 z.heap.keys.card := by
    have read := block swapCode (b:=0) (dst:=1) (m:=z) (n:=k)
      (by simp [swapCode,runOps,Op.apply,Memory.set,k,ptr,Function.update,keepL.2 6 (.inr (by decide)),ptrR]) rfl
    simpa [swapCode,Op.allocations] using read
  have hk : k.heap=m.heap := keepL.1
  have lowP := choiceP.bound ll
  obtain ⟨n,q,walkR,keepR,cur,choiceQ⟩ := run archive true loc ys k (by simp [k,Memory.set]) (hk ▸ rightRow)
    (hk ▸ srcR) idxR (neg_lt_neg rr) rd inner above ⟨w,hw,neg_le_neg rw_⟩ apart spacing
    (fun side q near x hx => wing p q choiceP (.outside near side) x
      ⟨lowP.trans (rr.trans (neg_lt_neg_iff.mp hx.2)),neg_lt_neg_iff.mp hx.1⟩ (.inr ⟨r,right,neg_lt_neg_iff.mp hx.2⟩))
    ⟨low,ml,neg_le_neg (before_.trans (lowL.trans ord.le))⟩
  have haltL : code false (finish false)=.halt := by
    rw [code,finish,Branch.switch_right]
    have stopped := halt (blocks false) (b:=4) rfl rfl z
    change instruction (blocks false) (entry (blocks false) 4)=.halt at stopped
    rw [stopped]; rfl
  have mid_ := Link.sequence_runs (entry swapCode 0) walkL change_ haltL rfl rfl rfl
  have haltM : switchedMid (Link.right _ (entry swapCode 1))=.halt := by
    rw [switchedMid,Link.right_code]
    have stopped := halt swapCode (b:=1) (by simp [swapCode]) (by simp [swapCode]) k
    change instruction swapCode (entry swapCode 1)=.halt at stopped
    rw [stopped]; rfl
  have full := Link.sequence_runs (start true) mid_ walkR haltM rfl rfl rfl
  have strict := lowP.trans (neg_lt_neg_iff.mp (choiceQ.bound (neg_lt_neg rr)))
  obtain ⟨part⟩ := archive.slice ((archive.index p).mp choiceP.record) ((archive.index q).mp choiceQ.record) strict
  refine ⟨n,p,q,part,full.weaken (by decide) ?_,keepR.1.trans hk,?_,cur,?_,?_,choiceP,choiceQ,strict,part.cover⟩
  · change max (max (max (max m.heap.keys.card z.heap.keys.card) z.heap.keys.card) k.heap.keys.card) k.heap.keys.card≤m.heap.keys.card
    simp [keepL.1,hk]
  · rw [keepR.2 7 (.inr (by decide))]; simp [k,Memory.set]
  · rw [keepR.2 1 (.inl rfl)]; simp [k,Memory.set,Function.update,keepL.2 1 (.inl rfl)]
  · rw [keepR.2 9 (.inr (by decide))]; simp [k,Memory.set,Function.update,keepL.2 9 (.inr (by decide))]

end DCH.Merger.Physical.GuardSelect
