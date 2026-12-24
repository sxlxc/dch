module

public import DCH.Merger.Machine.GuardSeekGeometry
public import DCH.Merger.HistoricalSlice
import Mathlib.Tactic

/-! The two guard searches share the packet, directory, and a single
archive of actual old records. The machine passes the first site's address
in register seven across the second search. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSeek
open PointerMachine FingerTree.Code FingerTree.Code.Flow Historical Set Overlay GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => Row S V G

def swapCode (b : Fin 2) : Block (Fin 2) := if b=0 then ⟨[.copy 0 7,.copy 6 0],.go 1⟩ else ⟨[],.stop⟩
abbrev mid := Link.thenCode (instruction (blocks false)) (instruction swapCode) (entry swapCode 0)
abbrev pairCode := Link.thenCode mid (instruction (blocks true)) (entry (blocks true) 0)
abbrev pairEntry := Link.left (Fintype.card (Pos (blocks true))) (Link.left (Fintype.card (Pos swapCode)) (entry (blocks false) 0))
abbrev pairEnd := Link.right (Fintype.card (Pos (blocks false))+Fintype.card (Pos swapCode)) (entry (blocks true) 4)

theorem pair {A : Set ℝ} {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (l r : Point) (m : Memory)
    (srcL : Thread m.heap false loc xs) (srcR : Thread m.heap true loc ys) (argL : m.regs 0=head xs) (argR : m.regs 6=head ys)
    (idxL : Indexed false archive.certs archive.equalities xs l.1) (idxR : Indexed true archive.certs archive.equalities ys r.1)
    (leftEnd : ∃ p∈a::archive.records, p.toRight.1≤l.1) (rightEnd : ∃ p∈a::archive.records, r.1≤p.toLeft.1)
    (order_ : l.1<r.1) (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) A)
    (zoneL : ∀ p, Nearest false archive.certs archive.equalities p l.1 → ∀ x∈Ioo p.point.1 l.1, x∈A)
    (zoneR : ∀ q, Nearest true archive.certs archive.equalities q r.1 → ∀ x∈Ioo r.1 q.point.1, x∈A) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode pairCode)
      ⟨pairEntry,m.regs,m.heap⟩ ⟨pairEnd,n.regs,n.heap⟩ 203 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
      Nearest false archive.certs archive.equalities p l.1 ∧ Nearest true archive.certs archive.equalities q r.1 ∧
      p.point.1<q.point.1 ∧ part.live.Covers archive.selected := by
  obtain ⟨u,hu,lu⟩ := leftEnd
  obtain ⟨v,hv,rv⟩ := rightEnd
  have left := (archive.index u).mpr hu
  have right := (archive.index v).mpr hv
  obtain ⟨ll,ml,before⟩ := (brackets left).1
  obtain ⟨rr,mr,after_⟩ := (brackets right).2
  have lower : u.point.1≤l.1 := (owner_before false u).trans lu
  have upper : r.1≤v.point.1 := (neg_le_neg_iff.mp (owner_before true v)).trans' rv
  obtain ⟨z,p,_,first,keepL,pointer,_,_,_,nearL⟩ := guard_on false loc xs m srcL argL idxL
    ⟨u,left,lu⟩ apart spacing zoneL ⟨rr,mr,by exact order_.le.trans (upper.trans after_)⟩
  let k := (z.set 7 (.ptr (loc p))).set 0 (head ys)
  have next_ : Trace (machine swapCode) (state swapCode (entry swapCode 0) z) (state swapCode (entry swapCode 1) k) 3 z.heap.keys.card := by
    have read := block swapCode (b:=0) (dst:=1) (m:=z) (n:=k)
      (by simp [swapCode,runOps,Op.apply,Memory.set,k,pointer,Function.update,keepL.2 6 (.inr (by decide)),argR]) rfl
    simpa [swapCode,Op.allocations] using read
  have hk : k.heap=m.heap := keepL.1
  obtain ⟨n,q,_,last,keepR,current,_,_,_,nearR⟩ := guard_on true loc ys k (hk ▸ srcR) (by simp [k,Memory.set,Function.update]) idxR
    ⟨v,right,neg_le_neg rv⟩ apart spacing (fun q near x hx => zoneR q near x ⟨neg_lt_neg_iff.mp hx.2,neg_lt_neg_iff.mp hx.1⟩) ⟨ll,ml,neg_le_neg (before.trans (lower.trans order_.le))⟩
  have stopL := halt (blocks false) (b:=4) rfl rfl z
  have midtrace := Link.sequence_runs (entry swapCode 0) first next_ stopL rfl rfl rfl
  have stopM : mid (Link.right (Fintype.card (Pos (blocks false))) (entry swapCode 1))=.halt := by
    rw [mid,Link.right_code]
    have st := halt swapCode (b:=1) (by simp [swapCode]) (by simp [swapCode]) k
    change instruction swapCode (entry swapCode 1)=.halt at st
    rw [st]; rfl
  have full := Link.sequence_runs (entry (blocks true) 0) midtrace last stopM rfl rfl rfl
  have strict : p.point.1<q.point.1 := ((owner_before false p).trans nearL.2.1).trans_lt
    (order_.trans_le (neg_le_neg_iff.mp ((owner_before true q).trans nearR.2.1)))
  obtain ⟨part⟩ := archive.slice ((archive.index p).mp nearL.1) ((archive.index q).mp nearR.1) strict
  refine ⟨n,p,q,part,full.weaken (by decide) ?_,keepR.1.trans hk,?_,current,?_,?_,nearL,nearR,strict,part.cover⟩
  · change max (max (max (max m.heap.keys.card z.heap.keys.card) z.heap.keys.card) k.heap.keys.card) k.heap.keys.card≤m.heap.keys.card
    simp [keepL.1,hk]
  · rw [keepR.2 7 (.inr (by decide))]; simp [k,Memory.set,Function.update]
  · rw [keepR.2 1 (.inl rfl)]; simp [k,Memory.set,Function.update,keepL.2 1 (.inl rfl)]
  · rw [keepR.2 9 (.inr (by decide))]; simp [k,Memory.set,Function.update,keepL.2 9 (.inr (by decide))]

end DCH.Merger.Physical.GuardSeek
